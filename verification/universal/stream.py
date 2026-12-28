"""Replay the universal bound with a producer and a separate integer reader.

No saved certificate, third-party solver or Python package is needed.
Use python3 stream.py or python3 stream.py --jobs 2 for two pipelines.
The optional --save DIR creates a compressed transcript in a new directory.
Use --read DIR to check a transcript using only check.cpp and xz.
The optional --sanitize flag requests undefined-behavior checking in both
C++ programs. It requires Clang with its sanitizer runtime installed.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory, TemporaryFile
import argparse
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPORT = re.compile(
    r"PASS part=(\d+) nodes=(\d+) geometric=(\d+) bundles=(\d+) rows=(\d+) "
    r"upper=(\d+) max_rows=(\d+) depth=(\d+)"
)


def produce(part, emitter):
    return [emitter, "880", "1447500", str(part), "16"]


def save_part(part, emitter, path):
    # A hint is just a suggestion. The whole new file is read back
    # through the independent checker before success is reported.
    tmp = path.with_suffix(".tmp")
    with tmp.open("xb") as out, TemporaryFile() as log:
        with subprocess.Popen(produce(part,emitter), stdout=subprocess.PIPE,
                              stderr=log) as p:
            try:
                subprocess.run(["xz", "-T1", "-4c"], stdin=p.stdout, stdout=out,
                               check=True)
            finally:
                p.stdout.close()
            if p.wait():
                log.seek(max(0, log.tell()-4096))
                raise RuntimeError(log.read().decode(errors="replace"))
    tmp.rename(path)


def replay(part, emitter, reader, opts):
    if opts.read or opts.save:
        file = (opts.read or opts.save)/f"part-{part:02}.bin.xz"
        if opts.save:
            save_part(part, emitter, file)
        pipeline = ["xz", "-dc", "--", file]
    else:
        pipeline = produce(part, emitter)
    with TemporaryFile() as report:
        with subprocess.Popen(
            pipeline,
            stdout=subprocess.PIPE, stderr=report,
        ) as producer:
            try:
                result = subprocess.run(
                    [reader, str(part)], stdin=producer.stdout,
                    text=True, stdout=subprocess.PIPE,
                )
            finally:
                producer.stdout.close()
            code = producer.wait()
        if code != 0 or result.returncode != 0:
            report.seek(max(0, report.tell()-4096))
            tail = report.read().decode(errors="replace")
            raise RuntimeError(
                f"Part {part} failed (input {code}, reader {result.returncode})."
                f"\nInput log (tail):\n{tail}"
            )
    line = result.stdout.strip()
    match = REPORT.fullmatch(line)
    if not match:
        raise RuntimeError(f"Unexpected checker output for part {part}: {line}")
    i, nodes, geo, cert, rows, upper, size, depth = map(int, match.groups())
    if i != part or nodes != 2*(geo+cert)-2 or not (0 <= upper <= rows):
        raise RuntimeError(f"Inconsistent checker report for part {part}")
    print(line, flush=True)
    return nodes, geo, cert, rows, upper, size, depth


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1,17), default=1)
    parser.add_argument("--sanitize", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--read", type=Path, help="check an existing xz transcript")
    mode.add_argument("--save", type=Path, help="save and check a new xz transcript")
    args = parser.parse_args()
    if args.save:
        args.save.mkdir(parents=True,exist_ok=False)
    if args.read and not args.read.is_dir():
        parser.error("The directory supplied to --read must exist.")
    with TemporaryDirectory(prefix="double-lattice-") as tmp:
        emitter = Path(tmp)/"emit"
        reader = Path(tmp)/"check"
        cxx = os.environ.get("CXX", "clang++")
        flags = [cxx, "-std=c++20", "-O3", "-ftrapv"]
        if args.sanitize:
            flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
        if not args.read:
            options = ["-DSTREAM"]
            subprocess.run(flags+options+[HERE/"proof.cpp", "-o", emitter], check=True)
        subprocess.run(flags+[HERE/"check.cpp", "-o", reader], check=True)
        # Running with more jobs changes only the return order of the reports.
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            reports = list(pool.map(lambda i: replay(i,emitter,reader,args), range(16)))
    nodes, geo, cert, rows, upper, size, depth = zip(*reports)
    print(f"Verified T=22/25 across all 16 parts. {sum(nodes)} nodes, "
          f"{sum(geo)} geometric leaves, {sum(cert)} bundles, "
          f"{sum(rows)} rows including {sum(upper)} upper bounds, "
          f"max bundle size {max(size)}, max depth {max(depth)}.")


if __name__ == "__main__":
    main()

