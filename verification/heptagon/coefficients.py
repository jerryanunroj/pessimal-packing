"""The degree-seven lower bound, with integer interval arithmetic.

Polynomials are homogeneous in three nonnegative coordinates with sum S=1.
Exponent triples index ordinary coefficients, with no multinomial factors.
"""

from itertools import pairwise, product

from constants import C, D, I, area, t, u, v


class Poly(dict):
    def __neg__(self):
        return self * (-1)

    def __add__(self, other):
        out = Poly(self)
        for e, x in other.items():
            out[e] = out.get(e, I(0)) + x
        return out

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, (I, int)):
            return Poly({e: x * other for e, x in self.items()})
        out = Poly()
        for e, x in self.items():
            for f, y in other.items():
                g = tuple(i + j for i, j in zip(e, f))
                out[g] = out.get(g, I(0)) + x * y
        return out

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly({(0, 0, 0): I(1)})
        for _ in range(n):
            out = out * self
        return out

    def __truediv__(self, n):
        return Poly({e: x / n for e, x in self.items()})


basis = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def linear(values):
    return Poly({e: I(x) for e, x in zip(basis, values)})


S = linear((1, 1, 1))


def T(n):
    a, b = I(1), I(0)
    for _ in range(n):
        a, b = a * u - b * v, b * u + a * v
    return b * (1 + a).reciprocal()


def slope(y):
    return t * (1 + y * y) / 2


def bounds(x, l):
    """Cubic under tan(tx/2), quadratic over cot(tx/2) when l>0."""
    r = x - S * l
    a = S - r
    t0, t1 = T(l), T(l + 1)
    gap = t1 - t0
    lower = (a * t0 + r * t1) * S**2 - a * r * (
        a * (gap - slope(t0)) + r * (slope(t1) - gap)
    )
    if l == 0:
        return lower, None
    q0, q1 = t0.reciprocal(), t1.reciprocal()
    upper = (a * q0 + r * q1) * S + a * r * (q1 - q0 + slope(q1))
    return lower, upper


def triangles():
    # Both triangular sections and the six sectors of the hexagon.
    for label in ("333", "243", "423", "113", "221"):
        sign = -1 if sum(map(int, label)) == 9 else 1
        yield label, tuple(tuple(sign * (1 - x) for x in v0) for v0 in basis)
    ring = ((0, -1, 1), (-1, 0, 1), (-1, 1, 0), (0, 1, -1), (1, 0, -1), (1, -1, 0))
    for label in ("133", "223", "241", "421"):
        for a, b in pairwise(ring + (ring[0],)):
            if all(
                (t != "1" or x <= 0) and (t != "4" or x >= 0)
                for corner in (a, b)
                for t, x in zip(label, corner)
            ):
                yield label, ((0, 0, 0), a, b)


def polynomials(key, vertices, slope_percent=50):
    label = key
    g = (-1, -1, -1 if all(int(k) % 2 for k in label) else 1)
    z = list(map(linear, zip(*vertices)))
    w = [linear([1 - abs(x) for x in row]) for row in zip(*vertices)]
    angles = []
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        row = [int(label[i]) + (g[j] < 0) * a[j] + (g[k] > 0) * a[k] for a in vertices]
        assert min(row) >= 0 and max(row) - min(row) <= 1
        angles.append(row)
    assert all(sum(r) == 7 for r in zip(*angles))
    # Corner data times 100, interpolated affinely. At a noncentral
    # vertex the sole nonzero possible slope belongs to the model slide.
    values = []
    for a, corner in enumerate(vertices):
        if not any(corner):
            values.append(
                {"133": (0, 0, 100), "223": (100, 100 - slope_percent, 100)}.get(
                    label, (0, 0, 0)
                )
            )
            continue
        assert corner.count(0) == 1
        i = corner.index(0)
        seq = [angles[(i + j * g[i]) % 3][a] for j in range(3)]
        values.append(tuple(100 * int(i == j and seq == [2, 3, 2]) for j in range(3)))
    rho = [linear(row) / 100 for row in zip(*values)]
    for i in range(3):
        for e in basis:
            assert 0 <= rho[i][e].p == rho[i][e].q <= w[i][e].p
    # A zero slope throughout the triangle makes the second choice smaller.
    choices = [(0, 1) if any(x.p for x in f.values()) else (1,) for f in rho]
    trig = [bounds(linear(row), min(row)) for row in angles]
    V = t * v
    H = [(S * (2 * u) + y * (1 - u)) * S + y * (S - y) * (V - 1 + u) for y in w]
    delta = [y * (S - y) * (2 * (1 - u) - V) for y in w]
    for bits in product(*choices):
        active = [y * b for y, b in zip(rho, bits)]
        k = [y * (sign * C) for y, sign in zip(active, g)]
        F = Poly()
        for i, b in enumerate(bits):
            F += w[i] * (S * (2 - 4 * b) - z[i]) / 4 + active[i] * (S - 2 * z[i]) / 2
        G = (F * (C * v) - S**2 * area) * 16 * S**5
        for i, (lower, upper) in enumerate(trig):
            j, r = (i + 1) % 3, (i + 2) % 3
            D1, U2 = H[j] - 2 * S * k[j], H[r] + 2 * S * k[r]
            G += lower * (D1 + U2) ** 2
            if upper is not None:
                error = (delta[j] + delta[r]) * (
                    S * (2 * (1 - u)) + (active[j] + active[r]) * (4 * C)
                )
                G -= upper * ((D1 - U2) ** 2 + S * error) * S
            else:
                x = linear(angles[i])
                # At the singular endpoint the three needed inequalities
                # are affine and can be checked at the triangle vertices.
                for e in basis:
                    assert rho[j][e].p == rho[j][e].q == 0
                    assert abs((w[j] - w[r])[e].p) <= (x - rho[r])[e].p
                neg = (x - rho[r]) * (V * V) + active[r] * (4 * C * C)
                G -= neg * (2 * t.reciprocal()) * S**6
        # Exact zero cases, by the one-dimensional slide.
        zeros = set()
        for a, z0 in enumerate(vertices):
            if z0.count(0) != 1:
                continue
            i = z0.index(0)
            if not bits[i] or rho[i][basis[a]].p != D:
                continue
            if [angles[(i + j * g[i]) % 3][a] for j in range(3)] == [2, 3, 2]:
                assert min(map(min, angles)) >= 1
                zeros.add(tuple(7 * x for x in basis[a]))
        yield bits, G, zeros


def slope_choice():
    """Vary just the middle slope of 223 on the starred triangle.

    Each coefficient is quadratic in the parameter. Interpolate from
    0, 1/2 and 1, then check values at 0.42 and 0.52 directly.
    """
    corners = ((0, 0, 0), (0, -1, 1), (-1, 0, 1))

    def two(percent):
        for bits, G, _ in polynomials("223", corners, slope_percent=percent):
            if bits == (1, 1, 0):
                return G[3, 0, 4], G[2, 0, 5]
        raise AssertionError("Missing branch")

    first, mid, last = two(0), two(50), two(100)
    for i in (0, 1):
        quadratic = 2 * (first[i] + last[i] - 2 * mid[i])
        linear = last[i] - first[i] - quadratic
        assert quadratic.q < 0
        if i == 0:
            assert (100 * linear + 84 * quadratic).p > 0
        else:
            assert linear.q < 0
        assert mid[i].above(39, 1000)
    assert 1000 * two(42)[0].q < -5 * D
    assert 1000 * two(52)[1].q < -6 * D
    print("PASS slope test on the edge b=0 of the starred triangle.")


def main():
    count = total = vanish = 0
    exponents = {(a, b, 7 - a - b) for a in range(8) for b in range(8 - a)}
    minima = {}
    zeros, cells, cases = {}, {}, {}
    for key, P in triangles():
        count += 1
        cells[key] = cells.get(key, 0) + 1
        for bits, G, exact in polynomials(key, P):
            cases[key] = cases.get(key, 0) + 1
            assert set(G) == exponents
            if (
                P == ((0, 0, 0), (0, -1, 1), (-1, 0, 1))
                and key == "223"
                and bits == (1, 1, 1)
            ):
                # Coefficient of a*c^6 in the worked example.
                y = G[(1, 0, 6)]
                assert 3008 * D < y.p * 100000 <= y.q * 100000 < 3009 * D
            # The two coefficients that explain the factor 1/4 in (14).
            if bits == (1, 1, 1) and key in ("333", "221"):
                sign = -1 if key == "333" else 1
                assert P == tuple(tuple(sign * (1 - z) for z in a) for a in basis)
                e = (6, 0, 1) if sign < 0 else (1, 0, 6)
                n = 285124 if sign < 0 else 60107
                value = G[e]
                assert n * D < value.p * 10**6 <= value.q * 10**6 < (n + 1) * D
                change = 32 * C * v
                assert change.above(423, 100)
                # r=0.18 and 0.265 are 0.07 and 0.015 from 1/4.
                loss = change * (70 if sign < 0 else 15) / 1000
                assert value.q < loss.p
            for e, value in G.items():
                total += 1
                if e in exact:
                    assert value.p <= 0 <= value.q and value.q - value.p < 10**6
                    vanish += 1
                    zeros[key] = zeros.get(key, 0) + 1
                else:
                    assert value.above(3, 100), (key, P, bits, e, value.p, value.q)
                    minima[key] = min(minima.get(key, 100 * D), value.p)
    assert (count, sum(cases.values()), total, vanish) == (18, 87, 3132, 71)
    # Triangles, polynomials, zeros, strict lower bound in thousandths.
    table = {
        "333": (1, 8, 12, 285),
        "243": (1, 1, 0, 248),
        "423": (1, 8, 12, 285),
        "133": (3, 8, 5, 248),
        "223": (6, 48, 32, 30),
        "241": (2, 2, 0, 374),
        "421": (2, 6, 5, 295),
        "113": (1, 2, 1, 295),
        "221": (1, 4, 4, 60),
    }
    assert set(minima) == set(table)
    print("Pattern   Triangles  Polynomials   Zeros   Positive bound in millionths")
    for key, (triangles_n, polynomials_n, number, threshold) in table.items():
        assert (cells[key], cases[key], zeros.get(key, 0)) == (
            triangles_n,
            polynomials_n,
            number,
        )
        assert minima[key] * 1000 > threshold * D
        print(
            f"{key:8s} {cells[key]:6d}     {cases[key]:6d}      {number:4d}     {minima[key] * 10**6 // D}"
        )
    print(
        f"PASS {count} triangles, {sum(cases.values())} polynomials, {total} coefficients, {vanish} exact zeros."
    )


if __name__ == "__main__":
    main()
    slope_choice()
