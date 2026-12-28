"""Rational verification of the scalar transfer bounds."""

from fractions import Fraction as R

from constants import C, D, area, t, u, v

if not __debug__:
    raise ValueError("Run without -O")
T = R("0.449")
U = R("0.901")
V = R("0.434")
K = R("0.305")
assert all(R(s.q, D) < b for s, b in ((t, T), (u, U), (v, V), (C, K), (area, R("1.533"))))
# Integrating sin(tr) >= r sin(t) gives h-m >= t*v*(1-b*b)/2.
# Square it, retaining both the linear and quadratic terms in 1-b*b.
tl, ul, vl, cu = R(t.p, D), R(u.p, D), R(v.p, D), R(C.q, D)
scale = R(".165") / cu
linear, quadratic, tangent = map(R, [".437", ".011", ".234"])
assert scale * 2 * ul * tl > linear
assert scale * tl**2 * vl / 4 > quadratic
assert scale * vl > tangent
half = R(1, 2)
for b in [half, 1]:
    assert linear * (1 + b) > half + b / 4
s = R(".445")
assert linear + quadratic * (1 - half**2) >= s
for b in [0, half]:
    assert 2 * tangent * (half - b) < 1 - b
assert (s + tangent / 4 - half, R(1, 4) - tangent, R(1, 4) + tangent - s) == tuple(
    map(R, [".0035", ".016", ".039"])
)
# Height derivative bounds used in Section 7.
assert (D - u.p) * D < t.p * v.p
assert t.q * v.q < 2 * (D - u.q) * D and u.p > C.q
print("PASS transfer and height bounds.")
