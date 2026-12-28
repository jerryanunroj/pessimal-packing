# From the paper to the Lean theorems

[Paper](../../pessimal-packing.pdf) · [Build instructions](README.txt) · [Reference results](results.txt) · [Theorem index](targets.txt)

The shortest route through the statements is [Manuscript/Statements.lean](Manuscript/Statements.lean), [Manuscript.lean](Manuscript.lean), then [kernel/Complete.lean](kernel/Complete.lean). The first file uses only Mathlib. The second identifies its definitions with those used throughout the proofs. The last supplies the verified finite proof.

Run `lake env lean -DwarningAsError=true Lemmas.lean` after the ordinary build to print the intermediate statements in paper order. [Lemmas.lean](Lemmas.lean) reads the declarations in the compiled modules. The full proof of Lemma 12 is in the second build.

The four conjuncts of `Pessimal.Certified.paper` have the following meanings. In this guide names beginning with `Heptagon` are absolute. Other theorem names are relative to `Pessimal`.

| Proposition in `Manuscript` | Scope | Proof |
| --- | --- | --- |
| `regularHeptagon` | Both density suprema, upper bound for moving disks, explicit attainment, uniqueness up to an isometry among doubly periodic maximizers | `Manuscript.theorem_one` or `Manuscript.theorem_one_by_windows` |
| `universalBound` | For every plane convex body one double lattice attains the best double-lattice density, at least \(22/25\), with a true limit for all moving centers | `Certified.theorem_two` |
| `localCorollary` | For each regular heptagon there is a Hausdorff neighborhood with the unrestricted density comparison and strictness off the affine class | `Manuscript.corollary` |
| `densityInterval` | Strict left endpoint and the two inequalities between it and the heptagon value in (1) | `Certified.interval` |

## What varies in the statements?

The plane is \(\mathbb C\) as a real vector space. Area is two-dimensional Lebesgue measure. A packing is a set of isometric images with pairwise disjoint interiors. No bound on the number of copies, periodicity or saturation is imposed in taking the unrestricted supremum. The observing center can be an arbitrary function of the radius. The density suprema use the origin, as in the introduction.

[Basic](Packing/Basic.lean) and [Family](Packing/Family.lean) establish the working notation. The area minimum \(\Delta(K)\) is `delta K`. The two densities \(\delta(K)\) and \(\delta_{\mathrm{DL}}(K)\) are `packingDensity K` and `dlDensity K`. The surface definitions `Manuscript.δ` and `Manuscript.δDL` use the area fraction in disks explicitly.

[Indexed](Packing/Indexed.lean) and `Manuscript.double_iff` reconcile two descriptions of a double lattice. In a family of sets a repeated copy occurs only once. The indexed construction needs disjointness for different indices as well. This distinction matters when the two families coincide. [Periods](Packing/Periods.lean) identifies invariance under all lattice translations with the existence of two independent periods. [Regular](Packing/Regular.lean) and `Manuscript.normalize` handle scale, position and orientation.

## Section 2. Half-length parallelograms

* [Extrema](Packing/Extrema.lean) proves existence of the extreme segments and of a minimizing direction. [Continuity](Packing/Continuity.lean) treats simultaneous variation of the body and the chord.
* **Lemma 1.** [Midpoints](Packing/Midpoints.lean) proves nonoverlap. [Periodic](Packing/Periodic.lean) controls cells cut by the boundary of an observing disk. [Construction](Packing/Construction.lean) produces the actual packing and its limit for each direction, then specializes to a minimizer.
* **Converse.** [Optimal](Packing/Optimal.lean) proves `Body.dlDensity_eq`, the formula \(\delta_{\mathrm{DL}}(K)=|K|/(2\Delta(K))\). The proof reduces the lattice in [GridReduce](Packing/GridReduce.lean). This also rules out the possibility that a different double lattice could do better.
* [Article](Packing/Article.lean) identifies the seven vertices, the two periods and the offset in Figure 1. `Seven.article_double` and `Seven.article_limit` prove nonoverlap and the claimed limiting density. [Estimates](Manuscript/Estimates.lean) gives the displayed coordinate bounds, the six endpoint calculations for Lemma 4 and the separate comparison with two sides at the cutoff. `Manuscript.value` encloses the printed decimal between consecutive multiples of \(10^{-15}\).

## Sections 3–7. The heptagon

### From triangles to arbitrary packings

**Lemma 2.** [Averaging](Averaging/Theorem.lean) passes from arbitrary packings to periodic ones and to saturated periodic ones. The files [Nearest](PeriodicMesh/Nearest.lean), [Hulls](PeriodicMesh/Hulls.lean) and [Pairing](PeriodicMesh/Pairing.lean) treat the geometry of the periodic mesh. Several centers can lie on one empty circle. The construction permits this degeneracy. [PeriodicStars](PeriodicStars.lean) and [PeriodicArea](PeriodicArea.lean) account for angles and areas over a period.

In [Transfer](PeriodicMesh/Transfer.lean), `Averaging.H7.paired_transfer` sums the contributions from opposite directions of an edge. `Averaging.H7.equality_everywhere` gives the equality conditions on empty-disk triangles. [Rigidity](PeriodicMesh/Rigidity.lean) proves periodic uniqueness. The normalized result is [Averaging.H7.regular_heptagon](PeriodicMesh.lean).

The second proof uses a boundary estimate in finite squares, [Asymptotic](Heptagon/Asymptotic.lean) and [Congruence](Heptagon/Congruence.lean). It obtains rigidity through [Uniqueness](Packing/Uniqueness.lean). [Audit](Audit.lean) checks that each route uses its own upper bound and periodic equality result. Both use the same local geometry. [Delete](Packing/Delete.lean) gives a packing obtained by deleting one copy that keeps the density and has no nonzero period.

### The local inequality

[Example](Example.lean) treats the horizontal slide of Figure 3. The four-copy configuration uses \(|s|\le 0.15\). [Areas](Example/Areas.lean) proves the rounded entries of Table 1. [Flow](Example/Flow.lean) proves the linear rule on the base all the way to \(|s|=v/2\). [Three](Three.lean) states Proposition 1 directly for three congruent sets. `Seven.Three.local_area_bound` includes equality up to congruence and relabeling. The coordinate version is [Heptagon.local_area_bound](Heptagon/Local.lean).

| Paper | Main steps in Lean |
| --- | --- |
| Definition of the transfer | [Pair](KernelH/Pair.lean) treats normal selection and ties. [Continuous](KernelH/Continuous.lean) proves joint continuity by projecting a closed set along a compact rectangle. [Symmetry](Three/Symmetry.lean) proves continuity under motions and invariance after reversing traversal under reflection. |
| Lemmas 3 and 4 | [Estimates](Three/Estimates.lean) proves `Seven.Three.transfer_cap` and `Seven.Three.strict_if_long` for the actual copies. These use [Penalty](KernelH/Penalty.lean) and [Long](Heptagon/Long.lean). An edge of length exactly \(2.09\) belongs to the strict case. |
| Lemma 5 | [Minimum](KernelH/Minimum.lean) minimizes over closed normal sectors. [Switch](KernelH/Switch.lean) controls ties. [Motion](KernelH/Motion.lean) forces three contacts. [ContactMinimum](Heptagon/ContactMinimum.lean) states `Seven.Three.ShortMinimum.contacts` for a minimum over all orientations and placements. |
| Lemma 6 | [Angles](KernelH/Angles.lean) and [Patterns](KernelH/Patterns.lean) reduce the labels and the two phases. [Contacts](Heptagon/Contacts.lean) proves `Seven.Three.ContactTriple.patterns` for any three contacts and any allowed normal choices. [ContactPatterns](KernelH/ContactPatterns.lean) spells out the nine possibilities. |
| Lemma 7 | In [Balance](KernelH/Balance.lean), `Heptagon.ShortEdge.Balanced.minimum` gives the minimum for affine corrections and uniqueness of the edge vectors. [Slide](KernelH/Slide.lean) and [Model](KernelH/Model.lean) handle the model identity. |
| Lemma 8 | [Polynomial](KernelH/Polynomial.lean), [Coefficients](KernelH/Coefficients.lean) and [Counts](KernelH/Counts.lean) give the actual degree-seven expansion and sign counts. |
| Equality | [Rigidity](KernelH/Rigidity.lean) and [Converse](KernelH/Converse.lean) give both implications. [Continuation](Packing/Continuation.lean) treats continuation across sides. |

For the coefficient arithmetic, digit \(i+8j\) in base \(2^{512}\) represents the monomial \(a^i b^j c^{7-i-j}\). [Expansion](KernelH/Expansion.lean) and [Digits](KernelH/Digits.lean) justify the representation and carry bounds. [Numerics](KernelH/Numerics.lean) proves enclosures of the real constants. Zeros are proved by exact identities.

[Certificate](KernelH/Certificate.lean) permits all eight affine choices on each of the 18 triangles, including redundant choices. `Heptagon.ShortEdge.Table.coefficient_calculation` separately uses the convention in Table 2. Of the 3,132 coefficients of the 87 polynomials, 71 vanish and 3,061 exceed \(0.030\). [Counts](KernelH/Counts.lean) also contains `table_two`, which gives each row's count and strict lower bound for the actual real coefficients, and `starred_example`, which encloses the coefficient of \(ac^6\). [Sensitivity](KernelH/Sensitivity.lean) proves necessary conditions for the stated coefficient tests when the transfer or central slope is varied.

### Corollary 1

The paper cites a local result for double lattices. The formal proof derives its own estimate. [Normalize](Near/Normalize.lean) fixes affine freedom. [Fan](Near/Fan.lean) measures a polygon inside the body, with additional sample points between the seven reference vertices. [Supports](Near/Supports.lean) and [Estimate](Near/Estimate.lean) bound the loss using those samples.

[Taylor](Packing/Taylor.lean) checks the constant, linear and quadratic terms of a weighted polynomial in eight variables, using exact arithmetic in a cubic field. [MatrixBound](Packing/MatrixBound.lean) proves strict local minimality from the diagonal bounds. [WeightedStability](Packing/WeightedStability.lean) turns the polynomial estimate into a geometric one. [LocalResult](Packing/LocalResult.lean) treats arbitrary nearby convex bodies and identifies the affine equality case for the double-lattice construction. For unrestricted density the corollary asserts strictness outside the affine class.

## Sections 8 and 9. From a body to seven parameters

**Proposition 2.** [Outer](Packing/Outer.lean) supplies strictly convex outer approximations by finite intersections of disks. [Gradient](Universal/Gradient.lean) and [Maximum](Universal/Maximum.lean) treat the overlap area and the variational maximum. [Rectangles](Universal/Rectangles.lean) applies stationarity. [Inscribed](Universal/Inscribed.lean) proves `Body.two_inscribed_rectangles` even if the body has flat sides. The conclusion gives an invertible change of coordinates. Both axis directions have chords of length at least two and all eight rectangle corners lie on the boundary.

**Lemma 9.** [Layout](Universal/Layout.lean) orders the offsets. [Polygon](Universal/Polygon.lean) calculates the area of the rectangle hull. In [PolygonBound](Universal/PolygonBound.lean), `Cert.Params.added_areas` and `Layout.added_area` give the four added triangles and the area increase \(2-D\). `Cert.Marked.strict_range` gives \(579/400<D<9/4\) under the small-area hypothesis. `Body.baseline` recovers \(\sqrt{3}/2\) without the finite lemma. [Dodecagon](Comparison/Dodecagon.lean) treats the disk example.

**Lemmas 10 and 11.** [Caps](Universal/Caps.lean) proves the disjointness and total area estimate for caps. [Projection](Tests/Projection.lean) proves the common weighted projection identity (45). [Direction](Tests/Direction.lean) eliminates the unknown excess length of the longest chord. [Example](Tests/Example.lean) proves both feasibility for the single test and exclusion for the two tests in Section 9.3. The finite-dimensional inequality `Tests.exclusion` is in [Weighted](Certificate/Weighted.lean). It allows arbitrary nonnegative weights and handles a column maximum of either sign.

## Section 10. Where computation enters the proof

There are three separate implications.

1. **Real geometry from Lemma 12.** [Statement](Certificate/Statement.lean) defines `Cert.parameterRange` and `Cert.Box.hasRows`. The ranges contain real points and include \(D=2\) on both sides. Each valid box has inequalities and a strict weighted comparison holding throughout the box. [Finitary](Certificate/Finitary.lean) combines `Cert.Marked.cap_vector` with these inequalities. `Cert.ClosedCoverage.area_bound` gives \(44\Delta(K)/25\le |K|\) for every plane convex body.
2. **Lemma 12 from an integer certificate.** [Tree](Certificate/Tree.lean) defines `Cert.Verified` and [Statement](Certificate/Statement.lean) proves `Cert.Verified.closed_coverage`. [Budget](Certificate/Budget.lean) treats the quadratic area bound and endpoint cases. [Finite](Certificate/Finite.lean) extracts a finite list of weighted boxes. [RealRows](Certificate/RealRows.lean), [Chord](Certificate/Chord.lean) and [Dual](Certificate/Dual.lean) justify the entries, validity on every real cap vector, and the strict sum. [Digits](Certificate/Digits.lean) and [Affine](Certificate/Affine.lean) treat the encoding of seven slopes in base \(2^{160}\). This portion is in the ordinary Lake build.
3. **The integer certificate.** [Emit](kernel/Emit.lean) proposes finite proof terms. Each direct subtree is checked by reduction, and each fork requires proofs for both children. [Forest](kernel/Forest.lean) derives `Cert.verified` from the 17 roots. [Complete](kernel/Complete.lean) applies the previous implications. This portion requires the full replay.

The compact [eight-point proof](Certificate/Octagon.lean) is also available in the ordinary build. The full replay regenerates it through the same procedure as the sixteen parts of the twelve-point proof. The [record format](../universal/FORMAT.md) describes the relationship to the separate C++ and Swift checks.

## Section 11. Strictness and the open question

[Reserve](Certificate/Reserve.lean) gives a positive allowance at a weighted box by dividing the strict margin by one plus the nonnegative column bound. Finiteness gives a common allowance. [Universal](Certificate/Universal.lean) controls the change in the area budget and the geometric exclusions when the target changes. `Cert.area_margin` gives a single improvement for every body. This quantifier order is needed for the strict lower bound on the infimum.

[Trapezoids](Comparison/Trapezoids.lean) proves `Comparison.cap_trapezoid`. [Afterword](Manuscript/Afterword.lean) proves the area comparison and `Manuscript.question_iff`. The latter identifies the sharp half-length question with a simultaneous assertion about the two infima. It does not resolve that question.
