"""Regression tests for real-coordinate bounds in check.cpp.

The driver uses the source through restrict_box and root, with test inputs
on an integer grid. Python computes the expected output independently with
rational intervals in the units of the paper, rounding only when moving an
endpoint back to the grid. This is a diagnostic, separate from coverage.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import os
import subprocess

if not __debug__:
    raise ValueError("Run with assertions enabled")

Q, P = 2**22, 2**23
T, ell, half = F(22,25), F(579,400), F(1,2)
source = Path(__file__).with_name("check.cpp")
driver = r"""
int main() {
    int size, part;
    while (std::scanf("%d%d", &size, &part) == 2) {
        Box box = root(size,std::max(0,part));
        long long budget = 0;
        if (part < 0) {
            for (Interval &a : box) {
                long long l,r;
                require(std::scanf("%lld%lld",&l,&r) == 2);
                a = {l,r};
            }
            budget = (long long)restrict_box(box,size);
        }
        std::printf("%lld",budget);
        for (const Interval &a : box)
            std::printf(" %lld %lld",(long long)a.lo,(long long)a.hi);
        std::puts("");
    }
}
"""


def down(x):
    return F(floor(x*Q), Q)


def up(x):
    return F(ceil(x*Q), Q)


class Empty(Exception):
    pass


class Interval:
    def __init__(self, l, r):
        self.l, self.r = l, r

    def restrict(self, lower, upper):
        self.l, self.r = max(self.l,down(lower)), min(self.r,up(upper))
        if self.l > self.r:
            raise Empty

    def factor(self, origin, sign):
        vals = [a+sign*b for a in (origin.l,origin.r) for b in (self.l,self.r)]
        return max(F(0), min(vals)), max(vals)

    def limit_factor(self, origin, sign, lo=None, hi=None):
        # Necessary bounds for v if lo <= base + sign*v <= hi.
        # The same box is also required to have base + sign*v >= 0,
        # but that condition is used separately by the checker.
        lo = -F(8) if lo is None else lo
        hi = F(8) if hi is None else hi
        endpoints = [sign*(lo-origin.r), sign*(hi-origin.l)]
        self.restrict(min(endpoints),max(endpoints))


def expected(n, box):
    D,x,y,a,b,c,h = [Interval(l,r) for l,r in box]
    s = Interval(down((D.l-1)/2),up((D.r-1)/2))
    r = Interval(down(1-D.r/2),up(1-D.l/2))
    constant = Interval(half,half)

    def turns(x,y,a,b):
        b.restrict(-r.r,r.r)
        for i,j in product((1,-1),repeat=2):
            left, bottom = x.factor(s,i)[0], b.factor(r,j)[0]
            right, top = a.factor(constant,i)[1], y.factor(s,j)[1]
            if right < 0 or top < 0 or left*bottom > right*top:
                raise Empty
            if left:
                b.limit_factor(r,j,hi=right*top/left)
            if bottom:
                x.limit_factor(s,i,hi=right*top/bottom)
            if top:
                a.limit_factor(constant,i,lo=left*bottom/top)
            if right:
                y.limit_factor(s,j,lo=left*bottom/right)

    try:
        for _ in range(2):
            x.restrict(max(0,y.l),s.r)
            y.restrict(0,x.r)
            if n == 12:
                turns(x,y,a,b)
                turns(y,x,c,h)
    except Empty:
        return None
    v = 2*T if n == 12 else 2*T-1
    d = max(D.l,min(D.r,v))
    poly = 3+d*d if n == 12 else d*d+2*d-1
    e = 4*T*d-poly
    if e < 0:
        return None
    return [ceil(P*e)] + [int(t*Q) for I in (D,x,y,a,b,c,h) for t in (I.l,I.r)]


def roots(n):
    x = half if n == 12 else F(5,8)
    a = half if n == 12 else F(0)
    b = up(1-ell/2) if n == 12 else F(0)
    for i in range(16):
        def endpoint(j):
            return down(down(ell)+(2-down(ell))*j/16)
        D = (endpoint(i),endpoint(i+1)) if n == 12 else (F(2),F(9,4))
        yield [D,(F(0),x),(F(0),x),(-a,a),(-b,b),(-a,a),(-b,b)]


def grid(box):
    return [int(x*Q) for bounds in box for x in bounds]


def check():
    commands, targets = [], []
    def add(n,part,box):
        if part == -1:
            commands.append([n,-1]+grid(box))
            targets.append(expected(n,box))
        else:
            commands.append([n,part])
            targets.append([0]+grid(box))

    # With an odd upper endpoint, the upper bound on Q*s is a half integer.
    witness = next(roots(8))
    witness[0] = (F(2), F(2)+F(1,Q))
    add(8,-1,witness)
    assert targets[0][4] == Q//2+1
    rng = Random(20261227)
    for n in (8,12):
        for part,box in enumerate(roots(n)):
            add(n, part, box)
            add(n, -1, box)
            for _ in range(32):
                sample = []
                for lo,hi in box:
                    l,r = int(lo*Q), int(hi*Q)
                    x0 = rng.randint(l,r)
                    x1 = rng.randint(l,r)
                    sample.append((F(min(x0,x1),Q), F(max(x0,x1),Q)))
                add(n,-1,sample)
    with TemporaryDirectory() as tmp:
        main = Path(tmp)/"probe.cpp"
        exe = Path(tmp)/"probe"
        main.write_text(source.read_text().split("// Affine form plus")[0] + driver)
        subprocess.run([os.getenv("CXX","clang++"),"-std=c++20","-O2","-ftrapv",
                        main,"-o",exe],check=True)
        data = "".join(" ".join(map(str,row))+"\n" for row in commands)
        proc = subprocess.run([exe], input=data, text=True, stdout=subprocess.PIPE, check=True)
    lines = proc.stdout.splitlines()
    assert len(lines) == len(targets)
    for command,line,want in zip(commands,lines,targets):
        got = list(map(int,line.split()))
        if want is None:
            assert got[0] == -1, (command,got,want)
        else:
            assert got == want, (command,got,want)
    print("PASS odd upper endpoint, x rounded up to 2097153 in grid units.")
    print(f"PASS {len(lines)} root and box comparisons against rational arithmetic.")


if __name__ == "__main__":
    check()
