module

public import Packing.Construction

@[expose] public section

/- The disk normalization and infima over all bodies. -/
namespace Pessimal
noncomputable section
open Set Metric MeasureTheory Filter Topology

theorem densityOf_eq (S : Set (Set ℂ)) (c : ℝ → ℂ) :
    densityOf S c = limsup (fun R => area (closedBall (c R) R ∩ ⋃₀ S) / (Real.pi*R^2)) atTop := by
  apply limsup_congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [fraction,area_disk _ hR,inter_comm]

theorem packingDensity_eq (K : Set ℂ) :
    packingDensity K = sSup {d | ∃ S, Family K S ∧
      limsup (fun R => area (closedBall (0:ℂ) R ∩ ⋃₀ S) / (Real.pi*R^2)) atTop = d} := by
  simp only [packingDensity,densityOf_eq]

def bodyInf (f : Set ℂ → ℝ) := sInf (f '' {K | Body K})

theorem body_bounds {H : Set ℂ} (hH : Body H)
    (hb : ∀ K, Body K → 44 / 25 * delta K ≤ area K) :
    22/25 ≤ bodyInf dlDensity ∧ bodyInf dlDensity ≤ bodyInf packingDensity ∧
    bodyInf packingDensity ≤ packingDensity H := by
  have hd {K} (hK : Body K) := hK.universal_lower_bound (hb K hK)
  have hdl : ∀ x ∈ dlDensity '' {K | Body K}, 22/25 ≤ x := by
    rintro _ ⟨K,hK,rfl⟩; exact hd hK
  have hp : ∀ x ∈ packingDensity '' {K | Body K}, 22/25 ≤ x := by
    rintro _ ⟨K,hK,rfl⟩; exact (hd hK).trans (Body.dlDensity_le hK)
  refine ⟨le_csInf ⟨_,H,hH,rfl⟩ hdl,le_csInf ⟨_,H,hH,rfl⟩ ?_,
    csInf_le ⟨_,hp⟩ ⟨H,hH,rfl⟩⟩
  rintro _ ⟨K,hK,rfl⟩
  exact (csInf_le ⟨_,hdl⟩ ⟨K,hK,rfl⟩).trans (Body.dlDensity_le hK)

theorem body_equal_of_sharp {H : Set ℂ} (hH : Body H)
    (he : dlDensity H = packingDensity H) (hb : ∀ K, Body K → dlDensity H ≤ dlDensity K) :
    bodyInf dlDensity = dlDensity H ∧ bodyInf packingDensity = packingDensity H := by
  have hdl : ∀ x ∈ dlDensity '' {K | Body K}, dlDensity H ≤ x := by
    rintro _ ⟨K,hK,rfl⟩; exact hb K hK
  have hp : ∀ x ∈ packingDensity '' {K | Body K}, packingDensity H ≤ x := by
    rintro _ ⟨K,hK,rfl⟩; exact he.symm.trans_le ((hb K hK).trans (Body.dlDensity_le hK))
  exact ⟨le_antisymm (csInf_le ⟨_,hdl⟩ ⟨H,hH,rfl⟩) (le_csInf ⟨_,H,hH,rfl⟩ hdl),
    le_antisymm (csInf_le ⟨_,hp⟩ ⟨H,hH,rfl⟩) (le_csInf ⟨_,H,hH,rfl⟩ hp)⟩

/-- The signed areas of the two base triangles of the half-length construction. -/
theorem triangle_mean {K : Set ℂ} {z p q : ℂ} (o : ℂ)
    (h : det z (p-q) = F K z) :
    (det (o+2*z-o) (2*(p+z)-o-o)/2 + det (2*(q+z)-o-o) (o+2*z-o)/2)/2 =
      F K z := by
  rw [← h]
  simp [det]
  ring

end
end Pessimal

