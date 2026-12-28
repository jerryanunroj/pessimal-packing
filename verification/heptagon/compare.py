"""Check containment of individually indexed coefficients across the two implementations."""

import coefficients as a
import independent as b
from flint import arb_mat

if not __debug__:
    raise ValueError("Run with assertions enabled")

A = {
    (key, tuple(sorted(P))): (
        P,
        {bits: (G, zeros) for bits, G, zeros in a.polynomials(key, P)},
    )
    for key, P in a.triangles()
}
checked = 0
maxwidth = 0
for key, r, g, sg, P in b.charts():
    p, ref = A.pop((key, tuple(sorted(P))))
    amap = [P.index(v) for v in p]
    ang = [b.angles(r, g, z) for z in P]
    left = [min(row) for row in zip(*ang)]
    samples = [tuple(sum(a0 * q for a0, q in zip(t, e)) for t in zip(*P)) for e in b.grid]
    masks = b.masks_for(key, P)
    assert set(masks) == set(ref)
    vals = arb_mat(
        [
            [7**7 * b.lower_bound(z, key, r, g, left, bits) for bits in masks]
            for z in samples
        ]
    )
    coeff = b.matrix.solve(vals)
    for col, bits in enumerate(masks):
        refpoly, zeros = ref[bits]
        for row, e in enumerate(b.grid):
            t = tuple(e[i] for i in amap)
            x = refpoly[t]
            y = coeff[row, col]
            assert (t in zeros) == y.contains(0)
            assert x.p < y * a.D < x.q, (key, P, bits, e, t, x.p, x.q, y)
            checked += 1
            maxwidth = max(maxwidth, x.q - x.p)
assert checked == 3132 and not A
print(
    "Individual coefficient containment checked:",
    checked,
    "maximum primary width",
    maxwidth,
    "units of 10^-14",
)
