"""Compare a Lean export with the exports of its blocks and joining steps.

Use a single --range with a corresponding steps.py --roots run, or omit
--range and supply a full export and a full steps.py run. The input file
can be plain text, xz or zstd. This is an inventory and proof comparison,
not a proof checker. See Sections 5 and 6 of README.txt for the checkers.
"""

import argparse
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import run as build
import steps
import terms
from recheck import read_hashes

# recheck imports the parser from the parent source directory.
from inspect_export import proof_stream


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path, help="the assembled export to compare")
    p.add_argument("--work", type=Path, required=True, help="directory of the checked build")
    p.add_argument("--steps", type=Path, required=True, help="directory produced by steps.py --out")
    p.add_argument("--range", type=int, choices=range(17), help="only compare this one range")
    p.add_argument(
        "--hashes", type=Path, help="also require these SHA-256 digests for block exports"
    )
    p.add_argument("-j", "--jobs", type=int, default=2, help="concurrent block exports")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("jobs must be positive")
    full = args.range is None
    roots = list(range(17)) if full else [args.range]
    file = args.file.resolve(strict=True)
    wd = args.work.resolve(strict=True)
    folder = args.steps.resolve(strict=True)
    hashes = read_hashes(args.hashes) if args.hashes else {}
    os.environ["LEAN_NUM_THREADS"] = "1"
    v = build.setup(wd, False)
    os.chdir(wd)
    build.verify_setup(v, allow_sample=(roots == [16]))
    table = build.jobs()
    owners = terms.by_owner(Path("jobs.txt"))
    lines, ids = steps.plan(table, roots, full)
    build.ensure(lines == (folder / "steps.plan").read_text().splitlines(), "wrong step plan")
    steps.dependencies(folder / "steps.map", ids, full)
    mapping = terms.mapping(folder / "steps.map")
    targets = {}
    for i, b in enumerate(owners):
        if table[b][0] in roots:
            targets.setdefault(b, []).append("boundaryBox" + str(i))

    def one(b):
        mod = f"Blocks.B{b}"
        with subprocess.Popen(
            ["leanexport", mod, "--", *targets[b]], stdout=subprocess.PIPE
        ) as proc:
            with proc.stdout:
                block = terms.Terms(owners).read(proc.stdout)
            build.ensure(proc.wait() == 0, "export failed for " + mod)
        if hashes:
            build.ensure(hashes.get(mod + ".ndjson") == block["raw"], "digest mismatch for " + mod)
        build.ensure(
            set(block["blocks"]) == {str(b)} and set(block["top"]) == set(targets[b]),
            "unexpected proofs in " + mod,
        )
        return block

    def parts():
        # Bound the number of inventories resident at once.
        order = sorted(targets)
        size = max(args.jobs, 64)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for j in range(0, len(order), size):
                batch = order[j : j + size]
                yield from pool.map(one, batch)
                build.say("Compared", j + len(batch), "of", len(order), "block inventories.")

    build.say("Reading the complete export." if full else "Reading range " + str(args.range) + ".")
    with proof_stream(file) as fp:
        whole = terms.Terms(owners).read(fp, progress=True)
    if full:
        with proof_stream(build.PROJECT / "exports/pessimal.ndjson.xz") as fp:
            ordinary = terms.Terms(owners).read(fp)
    else:
        ordinary = {"blocks": {}, "top": {}, "common": {}}
    with (folder / "steps.ndjson").open("rb") as fp:
        joined = terms.Terms(owners, mapping, whole["top"]).read(fp)
    build.say("SHA-256 of joining implications", joined["raw"])
    terms.compare_closed(whole, parts(), ordinary, joined, mapping)
    build.say("PASS. The export comparison agreed throughout.")


if __name__ == "__main__":
    main()
