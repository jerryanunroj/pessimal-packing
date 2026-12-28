"""Check sampled inequalities using direct rational arithmetic.

At each corner and the midpoint of a saved box, solve for the edge
coefficients directly and compare with the bounds in the transcript sample.
No affine forms, Taylor bounds, rounded ratios or line anchors are used here.
The independent full check of each *continuous* box is check.cpp.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise ValueError("Run with assertions enabled")

Q, P, G = 2**22, 2**23, 2**13


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def sub(a,b):
    return a[0]-b[0], a[1]-b[1]


def mul(k,a):
    return k*a[0], k*a[1]


def pair(z,e,f):
    d = det(e,f)
    a,b = det(z,f)/d, det(e,z)/d
    assert a >= 0 and b >= 0
    assert sub(z,mul(a,e)) == mul(b,f)
    return a,b


def check(row,p,E,D):
    i,k,l,r,u,v,t,mode,a,b,weight,rhs,*m = row
    n = len(E)
    assert len(m) == n and weight > 0 and 0 <= i < n
    if mode == 2:
        a,b,c = E[i-1],E[i],E[(i+1)%n]
        assert det(a,c)>0
        bound = max(0,det(a,b))*max(0,det(b,c))/det(a,c)
        assert P*bound <= -rhs
        assert all(v == (-P if j == i else 0) for j,v in enumerate(m))
        return
    assert mode in (0,1) and 0 <= t <= G
    X = sub(sub(p[i],p[k]),mul(F(-t,G),E[i]))
    W = det(X,E[i])
    assert W > 0
    M = [0]*n
    C = 0
    H = 2*D
    for sign,j,j2 in [(1,l,r),(-1,u,v)]:
        L,R = pair(mul(-sign,X),E[j],E[j2])
        M[j] += L
        M[j2] += R
        c = R*det(X,E[j2])/2
        # Use the unshifted edge endpoints, even if the reader used
        # different points on the supporting lines of the two edges.
        H += c-L*det(p[j],E[j])-R*det(p[j2],E[j2])
        C += c
    price = max(0,2*D-C)/W
    M[i] += price
    if price:
        z = mul(-1,E[i])
        if mode == 1:
            if det(z,E[b]) >= 0:
                a = (b-1)%n
            else:
                a,b = b,(b+1)%n
        A,B = pair(z,E[a],E[b])
        for j,h in [(a,A),(b,B)]:
            M[j] += price*h
            gap = max(0,det(sub(p[j],p[k]),E[j]))
            H -= price*h*gap
    assert H*P >= rhs
    assert all(t*P <= v for t,v in zip(M,m))


def selections(bounds):
    sides = [tuple(F(q,Q) for q in bounds[j:j+2]) for j in range(0,14,2)]
    assert len(sides) == 7 and all(l <= r for l,r in sides)
    yield from product(*[(l,r) if l != r else (l,) for l,r in sides])
    if any(l != r for l,r in sides):
        yield tuple((l+r)/2 for l,r in sides)


def main(path):
    stream = iter(path.read_text().splitlines())
    total = boxes = uppers = 0
    modes, sizes, types = set(), set(), set()
    for line in stream:
        T,n,k,cap,*bounds = map(int,line.split())
        assert T == 880 and n in (8,12) and 1 <= k <= 12 and cap >= 0
        types.add(n)
        sizes.add(k)
        rows = [list(map(int,next(stream).split())) for _ in range(k)]
        modes.update(row[7] for row in rows)
        largest = max(sum(row[10]*row[12+j] for row in rows) for j in range(n))
        assert P*sum(row[10]*row[11] for row in rows) > cap*max(0,largest)
        for D,x,y,a,b,c,h in selections(bounds):
            w, m = D/2, F(1,2)
            p = [(-a,-1-b),(m,-w),(x+w,y-m),(x+h+1,y+c),
                 (x+w,y+m),(m,w),(-a,1-b),(-m,w),
                 (x-w,y+m),(x+h-1,y+c),(x-w,y-m),(-m,-w)]
            if n == 8:
                p = [v for i,v in enumerate(p) if i%3]
            E = [sub(p[(i+1)%n],p[i]) for i in range(n)]
            A2 = sum(map(det,p,E))
            assert A2 == D*D+(3 if n == 12 else 2*D-1)
            assert cap >= P*(4*F(T,1000)*D-A2)
            for row in rows:
                check(row,p,E,D)
                uppers += int(row[7] == 2)
                total += 1
        boxes += 1
    assert boxes > 0
    if path == Path(__file__).with_name("audit-sample.txt"):
        assert (boxes,total,uppers) == (168,126042,19608)
        assert modes == {0,1,2} and sizes == set(range(1,13)) and types == {8,12}
    print(f"PASS {total} rational row evaluations in {boxes} boxes, including {uppers} cap bounds.")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("audit-sample.txt"))
