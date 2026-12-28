"""Exact scalar checks for the motion, angle exclusions and area table."""

from fractions import Fraction as F
from math import factorial

from constants import C, D, I, area, cubic, t, u, v

if not __debug__:
    raise ValueError("Run without -O")


def span(z, a, b):
    assert F(a) < F(z.p, D) <= F(z.q, D) < F(b)


span(u, ".90095", ".901")
span(v, ".4338", ".434")
span(C, ".3049", ".305")
span(area, "1.53267544", "1.53267545")
span(7 * t, "3.1415926", "3.1415927")
X = -6 * u * u + 7 * u / 2 + I(11) / 4
Y = v * (10 * u * u - u - I(7) / 2)
d = 1 + u
span(X, "1.0329", "1.033")
span(Y, "1.6125", "1.6126")
span(d, "1.9009", "1.9010")
span(X * X + Y * Y, F("1.9149") ** 2, F("1.9150") ** 2)
span((X - d) * (X - d) + Y * Y, F("1.8313") ** 2, F("1.8314") ** 2)


def rho(x):
    return 2 * (-111 + 492 * x - 356 * x * x) / 97


l, r = F(".90096886790241912"), F(".90096886790241913")
assert cubic(l) < 0 < cubic(r)
assert F(".892690686126508") < rho(r) < rho(l) < F(".892690686126509")
# Relative improvement in the parallelogram bound required in Section 11.
assert F("1.415") < 100 - 88 / rho(r) < 100 - 88 / rho(l) < F("1.425")
for e in (X, d - X):
    assert e.p > 0 and (d + e).above(2, 1)
    assert (Y * (2 * u * u - 1) - e * 2 * u * v).above(0, 1)
    assert (e * (3 * v - 4 * v * v * v) - Y * (4 * u * u * u - 3 * u)).above(0, 1)


# Polynomial check of the model constants. Entries are the coefficients
# of ascending powers of u. Reduce modulo 8u^3-4u^2-4u+1.
def add(*args):
    return [
        sum((f[j] if j < len(f) else 0) for f in args) for j in range(max(map(len, args)))
    ]


def mul(a, b):
    z = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i + j] += x * y
    return z


def vanishes(a):
    while len(a) > 3:
        top = a.pop() * F(1, 8)
        for j, x in enumerate((1, -4, -4)):
            a[len(a) - 3 + j] -= top * x
    assert all(x == 0 for x in a)


x = [F(11, 4), F(7, 2), -6]
y = [F(-7, 2), -1, 10]  # Y/v
vanishes(add(mul(x, [0, -3, 0, 4]), mul(y, [-1, 0, 5, 0, -4]), [0, -2]))
vanishes(add(mul(add(x, [-1, -1]), [1, 0, -2]), mul(y, [0, 2, 0, -2]), [0, -2]))
dy = mul(y, [1, 1])
vanishes(add(dy, [F(19, 4), F(-1, 2), -14]))
vanishes(add(mul(dy, [-222, 984, -712]), [0, -7 * 97]))
# Along the slide both oblique contacts persist as long as the
# respective tangential displacements have absolute value below 2v.
# The displacements are affine, so endpoints suffice. The base
# contact and the formula for its transfer hold when |s| <= v/2.
c2, s2 = 2 * u * u - 1, 2 * u * v
c3, s3 = 4 * u * u * u - 3 * u, 3 * v - 4 * v * v * v
for slide in [I(-15) / 100, I(15) / 100]:
    Z3 = c3 * Y - s3 * X + slide
    Z5 = -c2 * Y - s2 * (X - d) + slide * (2 * c2)
    for z in [Z3, Z5]:
        assert -2 * v.p < z.p <= z.q < 2 * v.p
    assert -v.p < 2 * slide.p <= 2 * slide.q < v.p
# Both areas and their mean rounded to six places in the figure.
for p, row in [
    (0, (1532675, 1532675, 1532675)),
    (3, (1523965, 1542263, 1533114)),
    (15, (1497900, 1589387, 1543643)),
]:
    s = I(p) / 100
    mean = area + s3 * s * s / 2
    for y0, n in zip((mean - C * s, mean + C * s, mean), row):
        span(y0, F(2 * n - 1, 2000000), F(2 * n + 1, 2000000))


# Area corners. Variables a, b, L are squares of lengths in the following function.
def test_area(a, b, L, goal):
    assert 4 * a * b - (a + b - L) ** 2 > 16 * goal**2, (a, b, L, goal)


m = 2 * F(u.p, D)
M = F("2.09")
R = F("2.90")
h2 = m * m + F(68, 165)
p = F(".068")
A = F("1.533")
w = F(1, 4)  # Transfer on a side of length at least R
m_upper = 2 * F(u.q, D)
assert F(".165") * (M * M - m_upper**2) > p and F(".305") * F(".434") / 2 < p
assert R < 2 * m and h2 < M * M < 2 * m * m
assert m_upper * m_upper + F(68, 165) < M * M
assert 2 * m_upper * m_upper < R * R
# Two uniform endpoint tests, the columns of Table 1.
for j, (a, b) in enumerate([(m * m, m * m), (h2, m * m), (h2, h2)]):
    for L, row in [(M, [15340, 15343, 15383]), (R, [15512, 16139, 16730])]:
        goal = F(row[j], 10000)
        assert goal > A
        test_area(a, b, L * L, goal + p * j)
# Sine of the largest angle and linear bound for every side penalty.
s = F(".4")
assert F(3, 4) > (2 * s) ** 2
assert m * m / 4 * (1 - m_upper * m_upper / 16) > (2 * s) ** 2
assert F(".165") * (M + m_upper) < s * m
assert w < s * m * (R - m_upper)
assert s * m * R - 2 * w > A and s * m * m + w > A
assert m * m * (R * R - m * m) > 4 * F("2.04") ** 2 and F("2.04") > A + w + 2 * p
test_area(M * M, M * M, m * m, F("1.5630") + 2 * p)
test_area(M * M, M * M, h2, F("1.5733") + 3 * p)

# Trigonometric comparisons. Arguments here are positive and at most 1.38*t.
T = F("3.1415926") / 7
U = F("3.1415927") / 7


def series(x, odd, terms):
    return sum(
        (-1) ** j * x ** (2 * j + odd) / factorial(2 * j + odd) for j in range(terms)
    )


def cl(r):
    return series(U * abs(F(r)), 0, 8)


def ch(r):
    return series(T * abs(F(r)), 0, 9)


def sl(r):
    return series(T * F(r), 1, 8)


def sh(r):
    return series(U * F(r), 1, 9)


lo = cl(1)
hi = ch(1)
assert F("0.9") < lo < hi < 1
assert m > 2 * M * sh(".99") and M < 2 * m * sl("1.38")
# For three contacts, 2 asin(m/4)>2t is equivalent to u>2v.
assert 0 < lo and 5 * lo * lo > 4

# The shifted-midpoint estimate. For r >= 2 the derivative of B_0
# is at most t/sqrt(2). The identity holds for all cosines c.
tlo, thi = F(".448"), F(".449")
vhi = F(".434")
uhi, ulo = F(".9010"), F(".90095")
K = F(".306")
assert tlo < T < U < thi
assert K * vhi * F(9, 16) < F(".075")
assert M**2 - 4 * K * K < 4 and 4 * K * K + 2 * F(".075") < F(".53")
assert F(".53") + 4 * vhi**2 < F("1.14") ** 2
for c in [-1, 0, 1]:  # quadratic identity
    assert F(".53") + 2 * (1 - c) - 2 * (1 - c * c) == 2 * (c - F(1, 2)) ** 2 + F(".03")
s = F(".33")
assert thi**2 < 2 * s * s and m > F("1.14") + 2 * s
assert K - (1 - uhi) / 2 < F(".26") < s * F(".8")
assert ulo / M > F(".42") and vhi / (m * tlo) < F(".54")
for g in [F(".42"), F(".54")]:
    assert abs(g - F(".5")) + g / 2 < F(".32")
# In the exceptional case a>3, one nonzero unfavorable slope
# saves at least .18 and two would force a<3.
for count in range(3):
    a = 2 * (F("2.76") - 1 - F(".18") * count)
    assert a == F("3.52") - F(".36") * count
    assert a < 3 or a + F(".8") * count < 4
print("PASS model, two area rows, long sides, midpoint estimate and contact angles.")
