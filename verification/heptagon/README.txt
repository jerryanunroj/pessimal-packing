The regular heptagon
====================

These files accompany Sections 2 through 7 of "The Packing Density of
the Regular Heptagon and a Universal Lower Bound". The paper proves a
local area inequality and determines when equality holds. The programs
here check the finite calculations in that argument. The Lean project
in ../lean/ proves the geometric reductions as well as the signs.

Primary calculations
--------------------

Run in this directory with Python 3.10 or later. Keep assertions enabled.
No packages or numerical solver are needed.

    python3 geometry.py
    python3 scalars.py
    python3 patterns.py
    python3 coefficients.py

geometry.py verifies the model equations, the displayed density, both
contact slides, and the entries in Figure 3 and Table 1. It also checks
the scalar estimates for closing a gap and the angle bounds for triples
with three contacts. It reduces model equalities modulo the cubic for
cos(pi/7) and uses rational alternating series for the remaining scalar
trigonometric comparisons.

scalars.py checks the transfer penalty and the height bounds.
patterns.py generates the nine patterns in Section 6.1, with cyclic
permutation and reflection taken into account. The signs imposed by
the extreme labels of (27) leave eighteen orientation triangles.

coefficients.py multiplies the homogeneous polynomials of Section 7.
constants.py supplies intervals with integer endpoints in units of
10^(-14) and checks the constants used to start the calculation.
Addition is exact on this grid. Products, divisions by positive
integers and reciprocals of positive intervals round outwards.

All nine rows of Table 2 use the same rule for slopes at noncentral
vertices. The full slope is kept precisely when (28) recognizes the
model. The slopes at the center of the hexagon are in Section 7.1.
If a slope vanishes identically on a triangle, only the second of
the two affine corrections in (29) is needed. This gives 87 choices
on 18 triangles. Each polynomial has 36 ordinary monomial coefficients
of degree seven. Of the 3,132 coefficients, 3,061 exceed 0.030.
Repeated occurrences of a vertex are counted.

For each of the other 71, the program checks the discrete conditions
in Lemma 8. In particular, each is a pure power at a model vertex.
An interval containing zero alone would not establish equality. The
slide at that vertex gives the exact identity and its equality case.
The script also checks the worked example for 223 and the coefficients
for 333 and 221 that restrict the choice of the transfer in (14). It also
checks the range of the middle slope parameter at the center in 223.

Additional calculations
-----------------------

    python3 independent.py
    python3 compare.py
    python3 identities.py

The first two need python-flint, tested with 0.9.0. The third needs
SymPy, tested with 1.14.0. checks.txt records the output of all seven
commands in order.

independent.py imports no project module. It constructs the orientation
triangles from their sign constraints, uses explicit affine formulas
for the slopes, solves the two support equations
and evaluates each polynomial on the grid of denominator seven. The 36
grid values determine all 36 coefficients. A linear solve in 200-bit
Arb ball arithmetic encloses the coefficients. Positivity is checked on
the coefficients themselves. The last decimal conversion is for display.

compare.py matches every exponent, vertex order and choice across the
two implementations and checks containment of the Arb enclosures in the
corresponding primary intervals.

identities.py checks that the corrected triangle areas on the model
slide agree with the area of the inscribed parallelogram. It verifies
the midpoint and gap derivatives, the coordinates in Figure 6 and the
equivalence between the shifted intersections and direct minimization.
It uses the tangents of two half-angles to verify closure,
the quadratic area and the half-angle formula. It also computes all six
cyclic and reflected model values directly from that formula. Multiplying
by sin(pi/7) makes the values rational functions of cos(pi/7). The cubic
divides all six numerators and is coprime to their denominators.

Scope
-----

These scripts check the identities and inequalities described above.
The Lean theorem Heptagon.ShortEdge.Table.coefficient_calculation
establishes the counts and signs for the paper's 87 polynomials
directly over the reals, using an integer encoding different from
the one here. Pessimal.Manuscript.theorem_one proves the upper bound,
attainment and periodic uniqueness. See ../lean/ROADMAP.md.
Run shasum -a 256 -c SHA256SUMS here to check file integrity.
