module

public import Packing.LocalDouble
public import Packing.Delete
public import Packing.Radial
public import Packing.ModelGeometry
public import Packing.Measurable
public import Certificate.Universal
public import Certificate.Roots

@[expose] public section

/- Joint entry point. The regular polygon and local results have no finite
certificate hypotheses. The universal estimates here have exactly the
root-coverage input. A separate finite proof must supply that input. -/
namespace Pessimal.Paper
noncomputable section
open Set Filter Topology

theorem universal_bound (checked : Cert.Verified) (K : Set ℂ) (hK : Body K) :
    ∃ S, DoubleLattice K S ∧ ∀ c, 22/25 ≤ densityOf S c ∧ densityOf S c = dlDensity K := by
  obtain ⟨S,hs,hl,ht⟩ := Cert.packing_limit checked K hK
  refine ⟨S,hs,fun c => ?_⟩
  rw [show densityOf S c = _ from (ht c).limsup_eq,hK.dlDensity_eq]
  exact ⟨hl,rfl⟩

/-- The finite comparisons leave a positive uniform margin above 22/25.
No numerical improvement is needed for the stated theorem. -/
theorem strict_infimum (checked : Cert.Verified) : 22/25 < bodyInf dlDensity := by
  obtain ⟨ε,he,h⟩ := Cert.area_margin checked
  refine lt_of_lt_of_le (show (22:ℝ)/25 < 22/25+ε/2 by linarith) ?_
  refine le_csInf ⟨_,Seven.H,Seven.H_body,rfl⟩ ?_
  rintro _ ⟨K,hK,rfl⟩
  change Body K at hK
  rw [hK.dlDensity_eq,le_div_iff₀ (mul_pos (by norm_num) hK.delta_pos)]
  linarith only [h K hK]

theorem gap (checked : Cert.Verified) {G : Set ℂ} (hG : Seven.IsRegularHeptagon G) :
    let u := Real.cos (Real.pi/7)
    let ρ := 2/97 * (-111+492*u-356*u^2)
    22/25 ≤ bodyInf dlDensity ∧ bodyInf dlDensity ≤ bodyInf packingDensity ∧
      bodyInf packingDensity ≤ packingDensity G ∧ packingDensity G = ρ := by
  obtain ⟨h1,h2,h3⟩ := body_bounds hG.body (Cert.area_bound checked)
  exact ⟨h1,h2,h3,hG.densities.1⟩

end
end Pessimal.Paper
