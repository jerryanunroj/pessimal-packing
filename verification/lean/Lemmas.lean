module
public import Pessimal

/-!
Run with `lake env lean -DwarningAsError=true Lemmas.lean` after
`lake build Pessimal`. This prints statements from the actual modules.
It introduces no new declarations. Lemma 12 here is the implication
from the checked subdivision. For its unconditional form and the final
theorem, use `sh statements.sh .replay` after the full build.
-/

open Pessimal

/- Lemma 1 and the double-lattice formula -/
#check Body.doubleLattice_limit
#check Body.delta_lower_bound
#check Body.dlDensity_eq
#check triangle_mean
#check Manuscript.model_digits
#check Seven.article_double
#check Seven.article_limit

/- Lemma 2. TransferInput states the conditions on the contributions
of the two sides of every edge and on each corrected face. -/
#print Averaging.Data.Plan
#print Averaging.Data.Tight
#print Averaging.TransferInput
#check Averaging.average
#check Averaging.average_equality
#check Averaging.H7.paired_maximizer
#check Averaging.H7.equality_everywhere

/- The slide and Table 1 -/
#check Seven.Slide.slide
#check Seven.Slide.horizontal_flow
#check Seven.Slide.table

/- Proposition 1 and Lemmas 3 and 4 -/
open Pessimal.Seven.Three
#print UnitCopy
#print Small
#print J
#print transfers
#print Congruent
#check local_area_bound
#check model_attains
#check transfer_formula
#check short_continuous
#check short_reverse
#check short_isometry
#check transfer_cap
#check Manuscript.endpoint_table
#check Manuscript.two_at_cut
#check strict_if_long

/- Lemmas 5 and 6 -/
#check Manuscript.short_range
#print ShortMinimum
#check ShortMinimum.contacts
#print ContactEntry
#print ContactTable
#print Heptagon.ShortEdge.Listed
#check ContactTriple.patterns

/- Lemmas 7 and 8, Table 2 and the two perturbations -/
open Heptagon.ShortEdge
#print Balanced
#print affineCost
#print Fit.excess
#check Balanced.minimum
#print Table.Entry.expands
#print Table.PrintedRow
#check Table.coefficient_calculation
#check Table.table_two
#check Table.starred_example
#check Sensitivity.why_quarter
#check Sensitivity.why_half

/- The local estimate underlying Corollary 1 -/
#check Seven.local_double_all
#check Manuscript.corollary

/- Proposition 2 and Lemma 9 -/
#print Corners
#check Body.two_inscribed_rectangles
#print Cert.Params.poly
#check Cert.Marked.hull_area
#check Layout.added_area
#check Cert.Marked.strict_range
#check Body.baseline

/- Lemmas 10 and 11 and the example with two directions -/
#check Tests.projection
#check Tests.directional
#check Tests.Example.one_feasible
#check Tests.Example.two_exclude
#print Tests.peak
#check Tests.exclusion
#check Tests.box_exclusion

/- Lemma 12 and its use for arbitrary convex bodies -/
#print Cert.parameterRange
#print Cert.RealPolygon.need
#print Cert.RealPolygon.roof
#print Cert.RealPolygon.Legal
#print Cert.Box.hasRows
#print Cert.ClosedCoverage
#check Cert.Verified.closed_coverage
#check Cert.Marked.cap_vector
#check Cert.ClosedCoverage.area_bound
#check Manuscript.theorem_two_of_finite_lemma

/- Section 11 -/
#check Cert.area_margin
#check Paper.strict_infimum
#check Comparison.cap_trapezoid
#check Manuscript.ratio_difference
#check Manuscript.question_iff
