"""Small exact checks for the geometry in Sections 8 and 9.

The first calculation verifies polynomial identities, including all eight
turns, on a determining set for quadratics in seven variables. The second
checks the D=5/3 example by direct substitution in the two tests. This file
does not import the search code or the integer reader.
"""
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise ValueError("Run with assertions enabled")

half = F(1, 2)
T = F(22, 25)
ell = F(579, 400)


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(t, a):
    return t*a[0], t*a[1]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def points(D, x, y, a, b, c, h):
    d = D/2
    return [
        (-a, -1-b), (half, -d), (x+d, y-half), (x+h+1, y+c),
        (x+d, y+half), (half, d), (-a, 1-b), (-half, d),
        (x-d, y+half), (x+h-1, y+c), (x-d, y-half), (-half, -d),
    ]


def edges(p):
    return [sub(v, u) for u, v in zip(p, p[1:]+p[:1])]


def area2(p):
    return sum(det(u,v) for u,v in zip(p, p[1:]+p[:1]))


def nodes():
    # The origin fixes the constant. Each +/- unit pair fixes one linear
    # and one diagonal coefficient. The pair sums give every mixed term.
    zero = (F(0),)*7
    yield zero
    units = [tuple(F(i == j) for i in range(7)) for j in range(7)]
    for v in units:
        yield v
        yield tuple(-a for a in v)
    for u,v in combinations(units, 2):
        yield tuple(a+b for a,b in zip(u,v))


def quadratics(D,x,y,a,b,c,h):
    p = points(D,x,y,a,b,c,h)
    E = edges(p)
    assert area2(p) == 3+D**2
    assert area2([v for i,v in enumerate(p) if i%3]) == D**2+2*D-1
    s,r = (D-1)/2, 1-D/2
    for i,value in ((0,r+b),(3,r+h),(6,r-b),(9,r-h)):
        assert area2([p[i-1],p[i],p[i+1]]) == value
    for i,j in product((-1,1), repeat=2):
        u = {(1,1):1, (1,-1):5, (-1,-1):7, (-1,1):11}[i,j]
        v = {(1,1):2, (1,-1):10, (-1,-1):8, (-1,1):4}[i,j]
        assert det(E[u-1], E[u]) == (half+i*a)*(s+j*y)-(s+i*x)*(r+j*b)
        assert det(E[v-1], E[v]) == (half+i*c)*(s+j*x)-(s+i*y)*(r+j*h)


def example():
    D = F(5,3)
    p = points(D, *([F(0)]*6))
    E = edges(p)
    e = 4*T*D-area2(p)
    assert e == F(4,45)
    assert all(p[(i+3)%12] == (-y,x) for i,(x,y) in enumerate(p))
    rows = []
    for shift in (0,3):
        def ix(j):
            return (j+shift)%12
        i,k = ix(1), ix(7)
        X = sub(p[ix(2)], p[k])
        assert X == (F(4,3), (-1 if shift == 0 else 1)*F(4,3))
        W = det(X,E[i])
        assert W == F(8,9)
        row = [F(0)]*12
        L = C = 0
        for sign,l,r in [(1,ix(5),ix(3)), (-1,ix(9),ix(11))]:
            assert mul(2,add(E[l],E[r])) == mul(-sign,X)
            c = det(X,E[r])
            # Eliminate the shift from the direct sum of edge projections.
            value = 2*det(p[l],E[l])+2*det(p[r],E[r])-c
            assert c == F(4,9) and value == F(14,9)
            assert value == sign*det(X,p[l])+2*det(sub(sub(p[r],p[l]),mul(half,X)), E[r])
            row[l] += 2
            row[r] += 2
            C += c
            L += value
        assert E[k] == mul(-1,E[i])
        price = (2*D-C)/W
        assert price == F(11,4)
        row[i] += price
        row[k] += price
        assert 2*D-L == F(2,9)
        assert {i for i,val in enumerate(row) if val} == {ix(j) for j in range(1,12,2)}
        rows.append(row)
    # The first test is compatible even with the individual cap bounds.
    d = [F(4,99) if i in (1,7) else F(0) for i in range(12)]
    assert sum(d) == F(8,99) < e
    assert sum(a*b for a,b in zip(d,rows[0])) == F(2,9)
    assert sum(a*b for a,b in zip(d,rows[1])) == 0
    for j in range(12):
        a,b,c = E[j-1], E[j], E[(j+1)%12]
        assert det(a,c)>0
        upper = det(a,b)*det(b,c)/det(a,c)
        if j in (1,7):
            assert upper == F(1,18)
        assert d[j] <= upper
    largest = max(a+b for a,b in zip(*rows))
    assert F(4,9)/largest == F(16,99) > e
    assert F(8,99)/e == F(10,11)
    print("PASS D=5/3, one feasible row with all single-cap bounds, two incompatible rows.")


if __name__ == "__main__":
    assert 1 < ell < 2*T and ell**2 - 4*T*ell+3 > 0
    assert (4*T*T-3)/2 == F(488,10000)
    assert (8*T-7)/2 == F(1,50)
    assert F(9,4)**2+2*F(9,4)-1 > 4*T*F(9,4)
    grid = list(nodes())
    assert len(grid) == len(set(grid)) == 36
    for node in grid:
        quadratics(*node)
    print("PASS two polygon areas, four added triangles, eight turns, scalar bounds.")
    example()
