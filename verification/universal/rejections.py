"""A diagnostic for the transcript parser, using the first saved part.

Usage: python3 rejections.py PATH_TO_CERTIFICATES
All corruptions are made in memory. No files in that directory change.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import lzma
import os
import subprocess

HERE = Path(__file__).resolve().parent


def cases(data):
    # Prior to the first system all tags are empty leaves or splits.
    pos = next(i for i,tag in enumerate(data) if tag >= 8)
    def change(i, value):
        return data[:i]+value+data[i+len(value):]
    yield "valid transcript", 0, data
    yield "empty input", 0, b""
    yield "missing last byte", 0, data[:-1]
    yield "trailing data", 0, data+b"!"
    yield "wrong root", 7, data
    yield "geometric exclusion at root", 0, b"\0"+data[1:]
    yield "out-of-range edge", 0, change(pos+2,b"\xff")
    yield "zero weight", 0, change(pos+3,b"\0"*4)
    yield "invalid mode", 0, change(pos+1,b"\xff")
    yield "too many rows", 0, change(pos,b"\xff")
    yield "missing leaf", 0, data[:pos]
    yield "out-of-range weight", 0, change(pos+3,b"\xff"*4)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    opts = parser.parse_args()
    with lzma.open(opts.directory/"part-00.bin.xz","rb") as f:
        data = f.read()
    with TemporaryDirectory() as tmp:
        program = Path(tmp)/"check"
        subprocess.run([os.getenv("CXX","clang++"),"-std=c++20","-O3","-ftrapv",
                        HERE/"check.cpp","-o",program],check=True)
        for i,(name,part,content) in enumerate(cases(data)):
            result = subprocess.run([program,str(part)], input=content, capture_output=True)
            accepted = result.returncode == 0 and result.stdout.startswith(b"PASS part=0 ")
            rejected = result.returncode == 1 and result.stderr.startswith(b"Rejected at node ")
            if not (accepted if i == 0 else rejected):
                raise ValueError(f"Unexpected result for {name}. {result.stderr!r}")
            print(f"PASS {name} {'accepted' if accepted else 'rejected'}")


if __name__ == "__main__":
    main()
