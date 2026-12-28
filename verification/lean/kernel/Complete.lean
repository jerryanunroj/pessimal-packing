module

public import Pessimal
public import Forest

@[expose] public section

/- Unconditional statements after checking the 17 ranges. Theorem 1
and the local corollary are also available from Pessimal alone. -/
namespace Pessimal.Certified
noncomputable section
open Set Filter Topology

/-- Lemma 12. The boxes cover both closed ranges, including D = 2 in each. -/
theorem finite_coverage (oct : Bool) :
    ∃ boxes : List Cert.Box, (∀ b ∈ boxes, b.hasRows oct) ∧
      ∀ p, Cert.parameterRange oct p → ∃ b ∈ boxes, b.Holds p :=
  Cert.verified.closed_coverage oct

/-- The equivalent lower bound on area for an arbitrary convex body. -/
theorem area_bound (K : Set ℂ) (hK : Body K) : 44/25 * delta K ≤ area K :=
  Cert.area_bound Cert.verified K hK

/-- Theorem 2. The same family works with every moving center. -/
theorem universal_bound (K : Set ℂ) (hK : Body K) :
    ∃ S, DoubleLattice K S ∧ ∀ c, 22/25 ≤ densityOf S c ∧ densityOf S c = dlDensity K :=
  Paper.universal_bound Cert.verified K hK

/-- The witnessing packing has a true limit. -/
theorem packing_limit (K : Set ℂ) (hK : Body K) :
    ∃ S, DoubleLattice K S ∧ 22/25 ≤ area K / (2 * delta K) ∧ ∀ c : ℝ → ℂ,
      Tendsto (fun R => fraction (⋃₀ S) (c R) R) atTop (𝓝 (area K / (2 * delta K))) :=
  Cert.packing_limit Cert.verified K hK

theorem density_bound (K : Set ℂ) (hK : Body K) :
    22/25 ≤ dlDensity K ∧ dlDensity K ≤ packingDensity K :=
  Cert.density_bound Cert.verified K hK

/-- Section 11. A finite collection of strict comparisons has some
uniform positive slack, without a claimed numerical size. -/
theorem strict_infimum : 22/25 < bodyInf dlDensity :=
  Paper.strict_infimum Cert.verified

/-- Both bounds in one statement. No equality of the infima is assumed. -/
theorem gap {G : Set ℂ} (hG : Seven.IsRegularHeptagon G) :
    let u := Real.cos (Real.pi/7)
    let ρ := 2/97 * (-111+492*u-356*u^2)
    22/25 < bodyInf dlDensity ∧ bodyInf dlDensity ≤ bodyInf packingDensity ∧
      bodyInf packingDensity ≤ packingDensity G ∧ packingDensity G = ρ ∧ dlDensity G = ρ :=
  ⟨strict_infimum,(Paper.gap Cert.verified hG).2.1,(Paper.gap Cert.verified hG).2.2.1,
    hG.densities⟩

theorem theorem_two : Manuscript.universalBound :=
  Manuscript.theorem_two_of_coverage Cert.verified

theorem interval : Manuscript.densityInterval :=
  Manuscript.interval_of_coverage Cert.verified

theorem paper : Manuscript.regularHeptagon ∧ Manuscript.universalBound ∧
    Manuscript.localCorollary ∧ Manuscript.densityInterval :=
  ⟨Manuscript.theorem_one, theorem_two, Manuscript.corollary, interval⟩

end
end Pessimal.Certified

#print axioms Pessimal.Seven.regular_heptagon_all
#print axioms Pessimal.Seven.local_corollary_all
#print axioms Pessimal.Cert.verified
#print axioms Pessimal.Certified.finite_coverage
#print axioms Pessimal.Certified.area_bound
#print axioms Pessimal.Certified.universal_bound
#print axioms Pessimal.Certified.packing_limit
#print axioms Pessimal.Certified.density_bound
#print axioms Pessimal.Certified.strict_infimum
#print axioms Pessimal.Certified.gap
#print axioms Pessimal.Certified.theorem_two
#print axioms Pessimal.Certified.interval
#print axioms Pessimal.Certified.paper
