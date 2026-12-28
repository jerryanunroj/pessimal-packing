"""Recover the input for audit.py from a saved transcript.

Take the first accepted example of each number of rows encountered in
each 12-vertex tree. Use the first 8-vertex tree only, as it repeats.
The additional print statements are put in a temporary source file.
The uninstrumented reader is the one used by stream.py.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def instrument():
    s = (HERE/"check.cpp").read_text()

    def insert(before, block):
        nonlocal s
        if s.count(before) != 1:
            raise ValueError("Cannot find a unique trace location")
        s = s.replace(before, block+"\n"+before)

    insert("struct Interval {", r"""
bool trace = false;
bool seen[13][13]{};
int run_number;
""")
    insert("    check(root(8,part),8);", "    run_number = part;")
    insert("        Polygon(box,n).bundle(code-7,budget);", r"""
        int count = code - 7;
        require(1 <= count && count <= 12);
        trace = (n == 12 || run_number == 0) && !seen[n][count];
        seen[n][count] = true;
        if (trace) {
            std::printf("880 %d %d %lld",n,count,(long long)budget);
            for (const auto &a : box)
                std::printf(" %lld %lld",(long long)a.lo,(long long)a.hi);
            std::puts("");
        }
""")
    insert("            ++upper_tests;", r"""
            if (trace) std::printf("%d 0 0 0 0 0 0 2 0 0",i);
""")
    insert("        Vec X=p[i]-p[k]+e[i].times(t,G);", r"""
        if (trace) std::printf("%d %d %d %d %d %d %lld %d %d %d",
                              i,k,j[0],j[1],j[2],j[3],(long long)t,mode,a,b);
""")
    insert("            gain+=w*v;", r"""
            if (trace) {
                std::printf(" %lld %lld",(long long)w,(long long)v);
                for (int j=0;j<n;++j) std::printf(" %lld",(long long)m[j]);
                std::puts("");
            }
""")
    return s


def sample(program, directory, part):
    name = directory/f"part-{part:02}.bin.xz"
    with subprocess.Popen(["xz","-dc","--",name], stdout=subprocess.PIPE) as xz:
        try:
            result = subprocess.run([program,str(part)], stdin=xz.stdout,
                                    text=True, capture_output=True)
        finally:
            xz.stdout.close()
        if xz.wait() or result.returncode:
            raise RuntimeError(f"Cannot read part {part}.\n{result.stderr}")
    lines = result.stdout.splitlines()
    if not re.match(f"PASS part={part} ",lines[-1]):
        raise ValueError(f"Did not see the checker's report in part {part}")
    return "\n".join(lines[:-1]) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1,17), default=1)
    parser.add_argument("--output", type=Path, help="write a new sample instead of comparing")
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        source = Path(tmp)/"report.cpp"
        source.write_text(instrument())
        exe = Path(tmp)/"report"
        subprocess.run([os.getenv("CXX","clang++"),"-std=c++20","-O3","-ftrapv",
                        source,"-o",exe],check=True)
        with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            parts = list(pool.map(lambda i: sample(exe,opts.directory,i), range(16)))
    output = "".join(parts)
    if opts.output:
        with opts.output.open("x") as f:
            f.write(output)
    elif output != (HERE/"audit-sample.txt").read_text():
        raise ValueError("The sample differs from the reference transcript.")
    print("PASS extracted data from all 16 parts.")
