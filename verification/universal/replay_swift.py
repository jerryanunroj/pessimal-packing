"""Optional audit of all saved parts with the Swift reader.

Run python3 replay_swift.py PATH_TO_CERTIFICATES --jobs 4 from this folder.
Only the diagnostic probes import the Python formulas and parser mutations.
The full reader is compiled directly from crosscheck.swift and has no project imports.
"""

import argparse
import lzma
import subprocess
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from rejections import cases
from rounding import Q, expected, grid, roots

if not __debug__:
    raise ValueError("Run without -O")

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "crosscheck.swift"
PROBE = r"""
while let line = readLine() {
    let vals = line.split(separator: " ").map {Int($0)!}
    let n = vals[0], part = vals[1]
    var box = Box(n,max(0,part))
    var b: Z = 0
    if part < 0 {
        for i in 0..<7 { box.axes[i] = RangeQ(vals[2*i+2], vals[2*i+3]) }
        b = box.budget(n)
    }
    var out = String(b)
    for i in 0..<7 { out += " \(box.axes[i].lo) \(box.axes[i].hi)" }
    print(out)
}
"""


def compile_swift(src, dest):
    subprocess.run(
        ["swiftc", "-O", "-module-cache-path", dest.parent / "modules", src, "-o", dest],
        check=True,
    )


def compare(work):
    # Use just the part defining the roots and interval operations for the probe.
    text = SOURCE.read_text()
    probe = work / "probe.swift"
    probe.write_text(text[: text.index("struct Axis {")] + PROBE)
    compile_swift(probe, work / "probe")
    cmds = []
    want = []

    def new(n, part, box):
        if part < 0:
            cmds.append([n, part] + grid(box))
            want.append(expected(n, box))
        else:
            cmds.append([n, part])
            want.append([0] + grid(box))

    rng = Random(20261227)
    witness = next(roots(8))
    witness[0] = (F(2), F(2)+F(1,Q))
    new(8, -1, witness)
    assert want[0][4] == Q//2+1
    for n in (8, 12):
        for part, box in enumerate(roots(n)):
            new(n, part, box)
            new(n, -1, box)
            for _ in range(32):
                candidate = []
                for a, b in box:
                    x, y = sorted(rng.randint(int(Q * a), int(Q * b)) for i in range(2))
                    candidate.append((F(x, Q), F(y, Q)))
                new(n, -1, candidate)
    # Add tight boxes with odd endpoints and degenerate coordinate intervals.
    # The signed halves in the definition of r are particularly sensitive.
    for n in (8, 12):
        for box in roots(n):
            a, b = (int(s * Q) for s in box[0])
            for c in [a | 1, (b - 1) | 1, ((a + b) // 2) | 1]:
                for radius in range(4):
                    for left in range(-2, 3):
                        exact = box.copy()
                        exact[0] = (F(c, Q), F(c + radius, Q))
                        if n == 12:
                            q = int((Q * 2 - c) // 2) + left
                            exact[4] = (F(q, Q), F(q, Q))
                        new(n, -1, exact)
    data = "".join(" ".join(map(str, cmd)) + "\n" for cmd in cmds)
    result = subprocess.run(
        [work / "probe"], input=data, capture_output=True, text=True, check=True
    )
    lines = result.stdout.splitlines()
    assert len(lines) == len(want)
    for cmd, expected_line, line in zip(cmds, want, lines):
        got = list(map(int, line.split()))
        assert got[0] == -1 if expected_line is None else got == expected_line, (
            cmd,
            got,
            expected_line,
        )
    print(f"PASS {len(lines)} root and box checks using rational endpoints")


def variations(exe, file):
    with lzma.open(file) as handle:
        data = handle.read()
    for i, (name, part, content) in enumerate(cases(data)):
        r = subprocess.run([exe, str(part)], input=content, capture_output=True, check=False)
        if i == 0:
            assert r.returncode == 0 and r.stdout.startswith(b"PASS part=0 ")
        else:
            assert r.returncode == 1 and r.stderr.startswith(b"Rejected"), (name, r.stderr)
    print(f"PASS control input and {i} rejections")


def replay(exe, folder, part):
    data = folder / f"part-{part:02}.bin.xz"
    with subprocess.Popen(["xz", "-dc", data], stdout=subprocess.PIPE) as xz:
        result = subprocess.run(
            [exe, str(part)], stdin=xz.stdout, text=True, stdout=subprocess.PIPE, check=False
        )
        xz.stdout.close()
        xz.wait()
        result.check_returncode()
        if xz.returncode:
            raise ValueError(f"Decompression failed for {data}")
    line = result.stdout.strip()
    if not line.startswith(f"PASS part={part} "):
        raise ValueError(f"Part {part} failed")
    counts = {k: int(v) for k, v in (s.split("=") for s in line.split()[1:])}
    assert counts["min_margin"] > 0
    assert counts["nodes"] == 2 * (counts["geometric"] + counts["bundles"]) - 2
    return line


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1, 17), default=1)
    args = parser.parse_args()
    files = [args.directory / f"part-{j:02}.bin.xz" for j in range(16)]
    if not all(f.is_file() for f in files):
        parser.error("Expected part-00.bin.xz through part-15.bin.xz")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        compare(work)
        exe = work / "reader"
        compile_swift(SOURCE, exe)
        variations(exe, files[0])
        order = sorted(range(16), key=lambda j: -files[j].stat().st_size)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = {p: pool.submit(replay, exe, args.directory, p) for p in order}
            for part in range(16):
                print(results[part].result(), flush=True)
    print("PASS both trees in all 16 parts")


if __name__ == "__main__":
    main()
