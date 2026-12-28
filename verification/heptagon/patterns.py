"""Enumerate the contact patterns from the angle and parity restrictions."""

from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise ValueError("Run without -O")


def rotations(t):
    return [t[i:] + t[:i] for i in range(3)]


def representative(signs, labels):
    # Reflection and reversing traversal flip the signs and reverse order.
    if signs.count(1) >= 2:
        signs = tuple(-s for s in reversed(signs))
        labels = labels[::-1]
    g, k = min(zip(rotations(signs), rotations(labels)))
    return g, "".join(map(str, k))


def possible(Z, signs, labels):
    if sum(labels) != 7 - Z:
        return False
    # Exact range of z_i when the other two coordinates belong to [-1,1].
    l, r = max(-1, Z - 2), min(1, Z + 2)
    for i, t in enumerate(labels):
        if t % 2 != ((signs[i - 2] < 0) + (signs[i - 1] > 0)) % 2:
            return False
        lo = t + F(Z - r, 2) - 1
        hi = t + F(Z - l, 2) + 1
        if hi <= 2 or lo >= 3:
            return False
    return True


def main():
    # 2 < theta_i/t < 3 and the shift from the label is at most 2.
    # For Z = 0 this also forces z_i < 0 at label 1 and z_i > 0 at 4.
    allminus, mixed = (-1, -1, -1), (-1, -1, 1)
    expect = {
        -2: {allminus: {"333"}, mixed: {"243", "423"}},
        0: {allminus: {"133"}, mixed: {"223", "241", "421"}},
        2: {allminus: {"113"}, mixed: {"221"}},
    }
    count = 0
    for Z in (-2, 0, 2):
        cases = {allminus: set(), mixed: set()}
        for g in product((-1, 1), repeat=3):
            for labels in product(range(1, 5), repeat=3):
                if possible(Z, g, labels):
                    signs, row = representative(g, labels)
                    cases[signs].add(row)
        assert cases == expect[Z]
        for rows in cases.values():
            for row in rows:
                if Z != 0:
                    count += 1
                    continue
                for signs in product((-1, 1), repeat=3):
                    if len(set(signs)) == 1:
                        continue
                    # Check which sign sectors can meet 2 < theta/t < 3.
                    # Maximize/minimize label - z_i/2 + p_j - p_k on each.
                    passes = all(
                        2 * int(t) - min(0, s) + 2 > 4 and 2 * int(t) - max(0, s) - 2 < 6
                        for t, s in zip(row, signs)
                    )
                    claimed = all(
                        (t != "1" or s < 0) and (t != "4" or s > 0)
                        for t, s in zip(row, signs)
                    )
                    assert passes == claimed
                    count += passes
    assert count == 18
    print("PASS nine contact patterns and eighteen orientation triangles.")


if __name__ == "__main__":
    main()
