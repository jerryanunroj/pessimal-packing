"""A second verification with python-flint. No project imports.

Generate sign domains from their defining inequalities. Solve the two
support equations for X,Y. Evaluate the polynomial lower bound on the
barycentric grid of denominator 7. Reconstruct the homogeneous polynomial
by a linear solve in 200-bit Arb ball arithmetic.
"""

from itertools import product
from math import prod

from flint import arb as R
from flint import arb_mat, ctx

ctx.prec = 200
t = R.pi() / 7
u, v = t.cos(), t.sin()
m, d = 2 * u, 1 + u
c3, s3 = (3 * t).cos(), (3 * t).sin()
c5, s5 = (5 * t).cos(), (5 * t).sin()
det = c3 * s5 - c5 * s3
X, Y = (m * s5 - (m + d * c5) * s3) / det, ((m + d * c5) * c3 - m * c5) / det
C, A = (X - d * c3) / 2, d * Y / 2


def require(test):
    if not test:
        raise ValueError("Failed verification")


# Row entries are number of model zeros, lower bound for the other
# coefficients in thousandths.
table = {
    "333": (12, 285),
    "243": (0, 248),
    "423": (12, 285),
    "133": (5, 248),
    "223": (32, 30),
    "241": (0, 374),
    "421": (5, 295),
    "113": (1, 295),
    "221": (4, 60),
}


def charts():
    for label in table:
        r = tuple(map(int, label))
        Z = 7 - sum(r)
        g = (-1, -1, -1 if label in ("333", "133", "113") else 1)
        for signs in product((-1, 1), repeat=3):
            if Z == 0:
                if label == "133" and signs[0] > 0:
                    continue
                if label == "241" and (signs[1] < 0 or signs[2] > 0):
                    continue
                if label == "421" and (signs[0] < 0 or signs[2] > 0):
                    continue
            corners = [
                tuple(x * y for x, y in zip(q, signs))
                for q in product((0, 1), repeat=3)
                if sum(x * y for x, y in zip(q, signs)) == Z
            ]
            if len(corners) == 3:
                yield label, r, g, signs, corners


def angles(label, g, z):
    if g[2] == 1:
        return (label[0] + z[1] + z[2], label[1], label[2] + z[0])
    return (label[0] + z[1], label[1] + z[2], label[2] + z[0])


def slopes(key, z):
    w = [7 - abs(a) for a in z]
    low = min(w)
    # Closed forms for the affine interpolants, in units of 1/7.
    if key in ("333", "423"):
        rho = w
    elif key in ("243", "241"):
        rho = [0, 0, 0]
    elif key == "133":
        rho = [max(0, -z[2]), 0, w[2]]
    elif key == "223":
        if z[0] <= 0:
            rho = [w[0], w[1] - R(low) / 2, w[2]]
        else:
            rho = [w[0], R(low) / 2, low]
    elif key == "421":
        rho = [0, w[1] - low, w[2] - low]
    elif key == "113":
        rho = [w[0], 0, 0]
    elif key == "221":
        rho = [0, w[1], w[2]]
    else:
        raise ValueError(key)
    require(all(0 <= a <= b for a, b in zip(rho, w)))
    return [R(b) / 7 for b in w], [R(a) / 7 for a in rho]


def masks_for(key, endpoints):
    values = [slopes(key, [7 * y for y in v0])[1] for v0 in endpoints]
    return list(
        product(*[(1,) if all(x == 0 for x in row) else (0, 1) for row in zip(*values)])
    )


def lower_bound(z7, key, label, g, left, bits):
    """z7=7*z is integral, as are the three interpolation endpoints."""
    z = [R(x) / 7 for x in z7]
    w, rho = slopes(key, z7)
    h = [m + t * v * a + (d - m - t * v) * a * a for a in w]
    err = [m + (d - m) * a * (2 - a) - b for a, b in zip(w, h)]
    b = [a * j for a, j in zip(rho, bits)]
    k = [C * j * l for j, l in zip(g, b)]
    result = -16 * A
    for i in range(3):
        result += (
            16
            * C
            * v
            * ((1 - 2 * bits[i]) * w[i] / 2 + b[i] / 2 - z[i] * (b[i] + w[i] / 4))
        )
    for i, x in enumerate(angles(label, g, z)):
        j, r = i - 2, i - 1
        p = left[i]
        y = x - p
        a, b1 = (p * t / 2).tan(), ((p + 1) * t / 2).tan()
        # Cardinal Hermite basis.
        T = (1 - y) * (1 - y) * (a * (1 + 2 * y) + y * t * (1 + a * a) / 2) + y * y * (
            b1 * (3 - 2 * y) - (1 - y) * t * (1 + b1 * b1) / 2
        )
        plus = h[j] + h[r] - 2 * (k[j] - k[r])
        result += T * plus * plus
        if p == 0:
            if key == "133":
                require(i == 0)
                result -= 2 * t * v * v * (w[1] - w[2]) + 8 * C * C * b[2] / t
            else:
                require((key, i) in (("243", 0), ("241", 2)))
                result -= 2 * t * v * v * x
        else:
            q0, q1 = (p * t / 2).cot(), ((p + 1) * t / 2).cot()
            L = (
                q0 * (1 - y) * (1 - y)
                + q1 * y * (2 - y)
                + t * y * (1 - y) * (1 + q1 * q1) / 2
            )
            diff = h[j] - h[r] - 2 * (k[j] + k[r])
            add = 2 * (err[j] + err[r]) * (d - m + 2 * C * (b[j] + b[r]))
            result -= L * (diff * diff + add)
    return result


grid = [e for e in product(range(8), repeat=3) if sum(e) == 7]
matrix = arb_mat([[prod(x**q for x, q in zip(p, e)) for e in grid] for p in grid])


def check():
    minima = {key: R(1000) for key in table}
    zero = {key: 0 for key in table}
    count = total = 0
    for key, r, g, signs, P in charts():
        count += 1
        ang = [angles(r, g, z) for z in P]
        left = [min(a) for a in zip(*ang)]
        require(all(0 <= min(a) <= max(a) <= min(a) + 1 for a in zip(*ang)))
        samples = [tuple(sum(a * q for a, q in zip(p, e)) for p in zip(*P)) for e in grid]
        masks = masks_for(key, P)
        rhs = arb_mat(
            [
                [7**7 * lower_bound(z, key, r, g, left, bits) for bits in masks]
                for z in samples
            ]
        )
        G = matrix.solve(rhs)
        for i, p in enumerate(grid):
            for j, bits in enumerate(masks):
                total += 1
                y = G[i, j]
                if y > 0:
                    require(y * 1000 > table[key][1])
                    minima[key] = min(minima[key], y.lower())
                else:
                    require(y.contains(0) and abs(y) < R("1e-40"))
                    require(7 in p and min(left) >= 1)
                    z = P[p.index(7)]
                    require(z.count(0) == 1)
                    a = z.index(0)
                    require(bits[a] == 1 and slopes(key, [7 * x for x in z])[1][a] == 1)
                    q = angles(r, g, z)
                    require(
                        q[a] == 2 and q[(a + g[a]) % 3] == 3 and q[(a - g[a]) % 3] == 2
                    )
                    zero[key] += 1
    require((count, total, sum(zero.values())) == (18, 3132, 71))
    print("Independent reconstruction. Minima below are rounded for display.")
    for key, mn in minima.items():
        require(zero[key] == table[key][0])
        print(f"{key:8s} {zero[key]:4d}     {float(mn):.8f}")
    print("PASS 18 triangles, 3132 coefficients, 71 model zeros.")


if __name__ == "__main__":
    check()
