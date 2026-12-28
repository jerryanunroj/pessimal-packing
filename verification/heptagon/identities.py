"""Symbolic audit of closure, slide and half-angle equations."""

import sympy as S

if not __debug__:
    raise ValueError("Run with assertions enabled")


def mean_area():
    # Read the two triangle areas and the inscribed parallelogram
    # directly from their coordinates, with arbitrary slide length.
    d, s, X, Y, b, c = S.symbols("d s X Y b c")  # b=sin(3t), c=cos(3t)
    V = S.Matrix([d, s])
    W = S.Matrix([X - s * b, Y + s * c])
    B = S.Matrix([X + s * b, -Y + s * c])
    upper = S.det(V.row_join(W)) / 2
    lower = S.det(B.row_join(V)) / 2
    # Sides of the parallelogram through the four contact midpoints.
    z = V / 2
    cross = (W - V) / 2 - (B - V) / 2
    F = S.det(z.row_join(cross))
    C = (X - d * c) / 2
    assert S.expand(upper + C * s - F) == 0
    assert S.expand(lower - C * s - F) == 0
    assert S.expand(F - d * Y / 2 - b * s**2 / 2) == 0
    print("Slide and inscribed parallelogram checks passed")


mean_area()


def det(A, B):
    return A[0] * B[1] - A[1] * B[0]


def midpoint():
    # Test the identity before imposing any closure conditions on velocities.
    r = S.symbols("r")
    Q = [S.Matrix(S.symbols(f"x{i} y{i}")) for i in range(3)]
    V = [S.Matrix(S.symbols(f"a{i} b{i}")) for i in range(3)]
    moving = [X + r * Y for X, Y in zip(Q, V)]
    area = sum(det(moving[i - 1], moving[i]) for i in range(3)) / 2
    first = sum(det(Q[i - 1] + Q[i], V[i] - V[i - 1]) for i in range(3)) / 2
    assert S.expand(S.diff(area, r).subs(r, 0) - first) == 0
    assert S.expand(S.diff(area, r, 2) - det(V[1] - V[0], V[2] - V[1])) == 0
    # The gap motion uses only two of the normals for its velocities.
    N = [S.Matrix(S.symbols(f"c{i} s{i}")) for i in range(3)]
    E = [Q[i - 2] - Q[i] for i in range(3)]

    def rot(v):
        return S.Matrix([-v[1], v[0]])

    changes = [rot(N[1] - N[2]), -rot(N[1]), rot(N[2])]
    k = S.symbols("k0:3")
    derivative = sum(
        det((Q[i] + Q[i - 2]) / 2 + k[i] * N[i], changes[i]) for i in range(3)
    )
    claimed = (
        (N[1].dot(E[1]) + N[2].dot(E[2]) + (N[1] + N[2]).dot(E[0])) / 2
        + k[1]
        - k[2]
        + k[0] * (N[2] - N[1]).dot(N[0])
    )
    error = -derivative - claimed
    for i in (1, 2):
        error = S.expand(error).subs(N[i][0] ** 2, 1 - N[i][1] ** 2)
    assert S.expand(error) == 0
    print("Midpoint and gap differential checks passed")


midpoint()
p, q, L = S.symbols("p q L")
h = S.symbols("h0:3")
k = S.symbols("k0:3")
s1, c1 = 2 * p / (1 + p * p), (1 - p * p) / (1 + p * p)
s2, c2 = 2 * q / (1 + q * q), (1 - q * q) / (1 + q * q)
s0, c0 = S.factor(s1 * c2 + c1 * s2), S.factor(s1 * s2 - c1 * c2)
s = [s0, s1, s2]
c = [c0, c1, c2]
r = [x * y for x, y in zip(s, h)]
P = s0 * s1 * s2
Y = [
    S.factor(
        (r[i - 1] - r[i - 2] + h[i] * (s[i - 2] * c[i - 1] - s[i - 1] * c[i - 2]))
        / (2 * s[i - 2] * s[i - 1])
    )
    for i in range(3)
]
y = [x + L * z for x, z in zip(Y, s)]
E = [
    (h[0], y[0]),
    (-c2 * h[1] - s2 * y[1], s2 * h[1] - c2 * y[1]),
    (-c1 * h[2] + s1 * y[2], -s1 * h[2] - c1 * y[2]),
]
for v in zip(*E):
    assert S.cancel(S.together(sum(v))) == 0
print("Closure checks passed")
K = (E[0][0] * E[1][1] - E[0][1] * E[1][0]) / 2
K0 = (sum(r) ** 2 - 2 * sum(z**2 for z in r)) / (8 * P)
assert S.cancel(S.together(K - K0 - P * L**2 / 2)) == 0
print("Area check passed")
J = (
    K0
    + sum(z * a for z, a in zip(Y, k))
    - sum(w * b for w, b in zip(s, k)) ** 2 / (2 * P)
)
D = [a - 2 * b for a, b in zip(h, k)]
U = [a + 2 * b for a, b in zip(h, k)]
G = sum(
    (1 - c[i]) / s[i] * (D[i - 2] + U[i - 1]) ** 2
    - (1 + c[i]) / s[i] * (D[i - 2] - U[i - 1]) ** 2
    for i in range(3)
)
assert S.cancel(S.together(G - 16 * J)) == 0
print("Half-angle check passed")

# Construct the new minimizing triangle directly from the three pairs of
# projection equations. Compare it with completing the square on the old
# uncorrected slide. No sign pattern or contact example is assumed.
N = [S.Matrix([1, 0]), S.Matrix([-c2, s2]), S.Matrix([-c1, -s1])]
Q = []
for i in range(3):
    # Side i-1 enters vertex i and side i leaves it.
    B = S.Matrix.vstack(N[i - 1].T, N[i].T)
    vtx = B.inv() * S.Matrix([D[i - 1] / 2, -U[i] / 2])
    Q.append(vtx.applyfunc(S.factor))


def normal(expr):
    return S.cancel(S.together(expr))


lam = -sum(m * l for m, l in zip(s, k)) / P
for i in range(3):
    displacement = Q[i - 2] - Q[i]
    mid = (Q[i - 2] + Q[i]) / 2
    assert normal(N[i].dot(displacement) - h[i]) == 0
    assert normal(N[i].dot(mid) + k[i]) == 0
    assert normal(det(N[i], displacement) - Y[i] - lam * s[i]) == 0
    incoming = det(N[i - 1], Q[i])
    outgoing = det(N[i], Q[i])
    j = (i + 1) % 3
    assert normal(2 * s[j] * incoming - c[j] * D[i - 1] + U[i]) == 0
    assert normal(2 * s[j] * outgoing - c[j] * U[i] + D[i - 1]) == 0
    side = det(Q[i], Q[i - 2]) / 2 + k[i] * det(N[i], displacement)
    assert normal(4 * side + U[i] * outgoing + D[i] * det(N[i], Q[i - 2])) == 0
assert (
    normal((K0 + P * lam**2 / 2) + sum(a * b.subs(L, lam) for a, b in zip(k, y)) - J) == 0
)
print("Shifted intersections match direct minimization on the entire slide")

# Resolve the possible zeros a second way. For all six choices of the
# distinguished side and its sign, substitute the model values in the
# half-angle identity and reduce v times the result modulo the cubic for u.
# At the vertex f_i=0 on every side. This calculation uses no intervals.
u = S.symbols("u")
v2 = 1 - u**2
cubic = 8 * u**3 - 4 * u**2 - 4 * u + 1
d = 1 + u
X = -6 * u**2 + S.Rational(7, 2) * u + S.Rational(11, 4)
C = (X - d * (4 * u**3 - 3 * u)) / 2
# In Figure 6 the bottom vertex of W-H is W-n_4. Its abscissa
# must be d/2+C. Using cos(4t)=8u^4-8u^2+1 verifies this directly.
ox = X - (8 * u**4 - 8 * u**2 + 1)
assert S.rem(S.expand(ox - d / 2 - C), cubic, u) == 0
print("The projection of the vertex W-n_4 is the shifted base midpoint")
A_over_v = (14 * u**2 + u / 2 - S.Rational(19, 4)) / 2
cs = {2: (2 * u**2 - 1, 2 * u), 3: (4 * u**3 - 3 * u, 4 * u**2 - 1)}
for i in range(3):
    for sign in (-1, 1):
        h = [2 * u] * 3
        h[i] = d
        slope = [0] * 3
        slope[i] = sign * C
        angles = [2] * 3
        angles[(i + sign) % 3] = 3
        excess = -16 * v2 * A_over_v
        for j, n in enumerate(angles):
            co, si_over_v = cs[n]
            a, b = (j + 1) % 3, (j + 2) % 3
            left, right = h[a] - 2 * slope[a], h[b] + 2 * slope[b]
            excess += (
                (1 - co) * (left + right) ** 2 - (1 + co) * (left - right) ** 2
            ) / si_over_v
        num, den = S.fraction(S.cancel(excess))
        assert S.rem(num, cubic, u) == 0
        assert S.degree(S.gcd(den, cubic), u) == 0
print("All six cyclic and reflected model values vanish modulo the cubic")
