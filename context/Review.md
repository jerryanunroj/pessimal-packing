# Review notes for the combined manuscript

[Paper](../pessimal-packing.pdf) · [Proof map](Proof-map.md) · [Reproduction instructions](../verification/README.md)

The notes record checks performed during preparation of the paper. Independent mathematical review is pending.

## What does each proof establish?

All Lean names in the last column are relative to `Pessimal`. See the [standalone definitions](../verification/lean/Manuscript/Statements.lean) and the [file guide](../verification/lean/ROADMAP.md).

| Claim | Argument in the paper | Lean |
| --- | --- | --- |
| Heptagon density and the displayed packing | Construction in Section 2, Lemma 2 and Proposition 1 | `Manuscript.theorem_one` and `Manuscript.theorem_one_by_windows` |
| Uniqueness among doubly periodic maximizers | Equality at every triangle and continuation across edges in Section 7.4 | Both proofs include uniqueness. `Seven.single_deletion` explains the periodicity qualification. |
| Local minimality of unrestricted density | Theorem 1 combined with Kallus's theorem for double lattices | `Manuscript.corollary` uses a direct proof of the local estimate. |
| Double-lattice density at least $`22/25`$ for every plane convex body | Lemma 1 and Sections 8–10 | `Certified.theorem_two` includes attainment of the best double-lattice density. |
| Strict lower endpoint in (1) | The finite collection of strict inequalities in Section 11 | `Certified.interval` |
| The heptagon minimizes density over all plane convex bodies | Open question in Section 11 | `Manuscript.question_iff` proves an equivalence. Neither infimum has been identified with the heptagon value. |

## The heptagon argument

**Where the proof now uses one calculation.** Equation (21) writes the derivative of area as the sum of determinants of edge midpoints and edge velocities. A transfer of slope $`k_i`$ moves the corresponding midpoint by $`k_iN_i`$. The proof uses this in three places.

1. For a gap, take the origin at the midpoint of the edge being shortened. The potentially adverse terms in (23) involve the sum and difference of two unit normals. These are perpendicular. The bound on the product $`k_0y_0`$ controls the cross term when their contributions are estimated together.
2. In the model triangle, the two sloping contacts give lines through the vertex $`O=W-n_4`$ of the upper heptagon. Taking $`O`$ as origin leaves only the base in the derivative. The horizontal distance $`O_x-d/2`$ equals $`C`$. Figure 6 illustrates this identity.
3. For every affine choice that bounds the transfer from below, construct the three centers by (33). Relative to the common origin each shifted midpoint has zero normal projection. The linear variation vanishes. Every nonzero slide raises the objective by $`\lambda^2\sin\alpha_0\sin\alpha_1\sin\alpha_2/2>0`$. The [symbolic check](../verification/heptagon/identities.py) compares this construction with direct minimization on the entire line.

**Signs, ties and endpoints.** At a tie of distinct normal families the nearest-normal choice reverses both $`g_i`$ and $`y_i`$, keeping the transfer fixed. Coincident families have weight zero. Lemma 5 takes the one-sided slope on the piece entered by the motion. The objective uses the continuous short-side rule up to length $`2.09`$ for the minimization. The actual transfer switches at that length, where Lemma 4 gives a strict bound. The long-side amount is $`1/4`$ in magnitude. Its positive sign requires an obtuse opposite angle, which cannot occur on both sides of a Delaunay edge.

**One proof for all nine patterns.** Lemma 6 uses $`2<\theta_i/t<3`$ and the parity conditions. At $`Z=0`$, labels 1 and 4 force opposite signs of the corresponding phase. The 18 resulting orientation triangles include the formerly separate patterns 241, 421 and 113. At every noncentral vertex (28) specifies which slope, if any, to keep. At the center only 133 and 223 require nonzero choices. Two affine alternatives are needed only where the interpolated slope parameter is nonzero somewhere on the triangle. This gives 87 polynomials.

**Zero tests.** When the angle interval starts at zero, the affine inequalities $`\rho_j=0`$ and $`|w_j-w_k|\le x_i-\rho_k`$ absorb the cotangent singularity in 243, 133 and 241. Actual triples have positive angles. [Integer interval arithmetic](../verification/heptagon/coefficients.py) and [200-bit Arb interpolation](../verification/heptagon/independent.py) give consistent enclosures for all 3,132 coefficients. The second calculation uses explicit formulas for the interpolated slopes. Of the coefficients, 3,061 exceed $`0.030`$. The other 71 are pure powers. Their intervals containing zero provide candidates only. At the indicated vertex every substitution is exact and (28) gives the original slide with its full linear correction. The excess vanishes only at its stationary position. Symbolic reduction modulo the cubic for $`u`$ gives an additional check for all six choices of the distinguished edge and its sign.

**Uniqueness.** In a doubly periodic maximizer each triangle must give equality. Because the three lengths are different, a neighbor across a fixed edge can arise only by reflection across the line of the edge or by a half-turn about its midpoint. The endpoint orientations rule out the half-turn on the base and the reflection on either sloping side. This argument concerns doubly periodic packings. Deleting finitely many copies from an infinite packing can preserve its density.

**The two global proofs.** The [dependency check](../verification/lean/Audit.lean) requires that the proof by periodic triangulations use `paired_transfer` and `paired_unique`. It rules out calls to the corresponding finite-window results. It does the converse for the second proof. Both arguments share the local triangle inequality, the coefficient estimates, and the construction attaining equality. Thus the two proofs give separate checks of the step from triangles to general packings.

## Geometry for arbitrary convex bodies

**Continuity and stationarity.** For $`z\in S`$ a chord with both endpoints interior comes from halving a chord of vector $`2z`$ towards a common interior point. Moving the two extreme segments towards it proves the lower semicontinuity required in Section 2. Intersections of disks give strictly convex approximations. The derivative of the overlap in Section 8.2 follows by integration over slices, ignoring only the exceptional heights of the two intersections and the extreme points. Differentiability of the boundary is unnecessary.

At a maximizing pair, a nonzero derivative in one vector would be a linear functional with a positive maximum on $`S`$ at that vector. On the boundary its value would be $`\Delta-F(z)\le0`$, a contradiction. The resulting equations yield $`[B(z),B(w)]=\Delta^2/[z,w]\le\operatorname{diam}(K)^2`$. This keeps the coordinate change invertible when passing to the limit.

**Areas and cap estimates.** In (42) the eight rectangle corners give twice the area $`D^2+2D-1`$. Below $`D=2`$ the four extra triangles add area $`2-D`$. The formulas agree at $`D=2`$. The proof checks both closed ranges at that endpoint. The [rational check](../verification/universal/identities.py) verifies both formulas, the four added areas and the eight turn identities by interpolation on a determining set for quadratic polynomials. It evaluates both test directions in Section 9.3, including the feasible cap vector for the first test.

**Direction of each inequality.** Apply (45) to the point at the top of a cap, to both ends of a half-length chord and to both ends of a longest chord. In the last use the weighted edge vectors sum to zero. The price in (52) is the positive part of $`2D-C`$ divided by $`W>0`$. This matters when the extra length of the longest chord can only improve the test. Nonnegative cap variables permit upward rounding on the left and downward rounding on the right. A cap upper bound enters after multiplication by $`-1`$.

## Closed intervals and rounding

The split points have integer coordinates in grid units. Membership of a box uses real inequalities, including both endpoints. The example in Section 10.1 takes $`Q=2^{22}`$ and $`d_+=2Q+1`$. The upper bound $`(d_+-Q)/2`$ on $`Qx`$ is then $`2\,097\,152.5`$. Rounding down could discard a half interval. The recorded endpoint is $`2\,097\,153`$. [rounding.py](../verification/universal/rounding.py) includes this case and compares the C++ reader with rational arithmetic on 1,089 inputs.

An earlier implementation used a further upper bound on $`x`$ from a four-point determinant. It once rounded the endpoint inward. The present proof obtains the range of $`D`$ directly from (42) and omits that additional restriction altogether. The proofs, transcripts and counts in this edition use the simpler subdivision.

The Swift reader also needs outward bounds for $`r=1-D/2`$. In grid units the lower and upper endpoints are $`\lfloor(2Q-d_+)/2\rfloor`$ and $`\lceil(2Q-d_-)/2\rceil`$. The [driver](../verification/universal/replay_swift.py) tests 3,009 root and box calculations against rational arithmetic, including odd endpoints, and runs a control input and eleven rejection tests.

## The coverage check

The [C++ reader](../verification/universal/check.cpp) and [Swift reader](../verification/universal/crosscheck.swift) process both trees in each of sixteen parts. Their [C++ counts](../verification/universal/results.txt) and [Swift counts](../verification/universal/swift-results.txt) agree in each part. In particular, counting the leaves in two ways gives

```math
35\,748+35\,727\,691=35\,763\,407+32.
```

The [stream description](../verification/universal/FORMAT.md) bounds the signed arithmetic. A [rational calculation](../verification/universal/audit.py) checks 126,042 row evaluations at corners and midpoints in a [sample of 168 boxes](../verification/universal/audit-sample.txt). It is useful for checking the implementation. Only the full interval calculation covers the continuous ranges.

The Lean build uses the same splits, directions and weights. It uses the common eight-point proof once, so the 17 roots have 555 fewer nodes and 165 fewer rows. The kernel checks the proposed proof terms using exact integers. [Coverage](../verification/lean/Certificate/Coverage.lean) and [the finite lemma](../verification/lean/Certificate/Finitary.lean) explain how this excludes a real cap vector in a hypothetical counterexample. The axioms for the subdivision and for the final theorem are reported separately. See the [replay instructions](../verification/lean/README.txt) for the distinction between a build of the geometric proofs and the full replay.
