"""Enclosures with integer endpoints in units of 10**(-14)."""

from fractions import Fraction as F

if not __debug__:
    raise ValueError("Run with assertions enabled")

D = 10**14


class I:  # [p/D,q/D], rounded outward
    def __init__(self, p, q=None):
        assert type(p) == int and (q is None or (type(q) == int and q >= p))
        if q is None:
            self.p = self.q = p * D
        else:
            self.p, self.q = p, q

    def __neg__(self):
        return I(-self.q, -self.p)

    def __add__(a, b):
        if type(b) == int:
            b = I(b)
        return I(a.p + b.p, a.q + b.q)

    __radd__ = __add__

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return b + (-a)

    def __mul__(a, b):
        if type(b) == int:
            b = I(b)
        P = [x * y for x in (a.p, a.q) for y in (b.p, b.q)]
        return I(min(P) // D, -(-max(P) // D))

    __rmul__ = __mul__

    def __truediv__(a, n):
        assert type(n) == int and n > 0
        return I(a.p // n, -(-a.q // n))

    def reciprocal(a):
        assert a.p > 0
        return I(D * D // a.q, -(-D * D // a.p))

    def above(a, p, q):
        return a.p * q > p * D


t = I(44879895051282, 44879895051283)
u = I(90096886790241, 90096886790242)
v = I(43388373911752, 43388373911759)


# Check the t interval using the alternating series and Machin's formula.
# Higher precision for these very short scalar checks.
def at(n, r):
    return sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(r))


assert (
    7 * F(t.p, D)
    < 16 * at(5, 14) - 4 * at(239, 5)
    < 16 * at(5, 15) - 4 * at(239, 4)
    < 7 * F(t.q, D)
)


def cubic(x):
    return 8 * x**3 - 4 * x * x - 4 * x + 1


assert cubic(F(u.p, D)) < 0 < cubic(F(u.q, D))
assert v.p**2 + u.q**2 < D**2 < v.q**2 + u.p**2
C = (-6 * u * u + 7 * u / 2 + I(11) / 4 - (1 + u) * (4 * u * u * u - 3 * u)) / 2
area = (1 + u) * v * (10 * u * u - u - I(7) / 2) / 2
