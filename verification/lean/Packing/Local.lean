module

public import Packing.Bounds
public import Packing.Hausdorff
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section

/- The implication from the cited local double-lattice theorem to the
unrestricted local statement. The cited result is a hypothesis here. -/
namespace Pessimal
noncomputable section
open Set Metric

def AffineImage (H K : Set ℂ) : Prop := ∃ e : ℂ ≃ᵃ[ℝ] ℂ, e '' H = K

def LocalDouble (H : Set ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ K : Set ℂ, Body K →
    (fun x => (1-ε) • x) '' H ⊆ K → K ⊆ (fun x => (1+ε) • x) '' H →
    dlDensity H ≤ dlDensity K ∧ (dlDensity H = dlDensity K → AffineImage H K)

def LocalPacking (H : Set ℂ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ K : Set ℂ, Body K → hausdorffDist H K < η →
    packingDensity H ≤ packingDensity K ∧
    (¬ AffineImage H K → packingDensity H < packingDensity K)

theorem Body.hausdorff_sandwich {H : Set ℂ} (hH : Body H)
    (h0 : (0:ℂ) ∈ interior H) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ K : Set ℂ, Body K → hausdorffDist H K < η →
      (fun x => (1-ε) • x) '' H ⊆ K ∧ K ⊆ (fun x => (1+ε) • x) '' H := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hi : (1+ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hp : 0 < 1+ε := by linarith
  refine ⟨min (ε*r) ((1-(1+ε)⁻¹)*r),lt_min (mul_pos hε hr)
    (mul_pos (sub_pos.mpr hi) hr),?_⟩
  intro K hK hη
  have hi' := hH.hausdorff_inner hK hb (sub_nonneg.mpr hε'.le) (sub_lt_self 1 hε)
    (by rw [sub_sub_cancel]; exact lt_of_lt_of_le hη (min_le_left _ _))
  have ho' := hH.hausdorff_outer hK hb (inv_pos.mpr hp).le hi
    (lt_of_lt_of_le hη (min_le_right _ _))
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    simpa using hi' hx
  · intro x hx
    exact ⟨_,by simpa using ho' hx,smul_inv_smul₀ hp.ne' x⟩

theorem localPacking_of_localDouble {H : Set ℂ} (hH : Body H)
    (h0 : (0:ℂ) ∈ interior H) (he : dlDensity H = packingDensity H)
    (hd : LocalDouble H) : LocalPacking H := by
  obtain ⟨ε,hε,hε',hd⟩ := hd
  obtain ⟨η,hη,hs⟩ := hH.hausdorff_sandwich h0 hε hε'
  refine ⟨η,hη,?_⟩
  intro K hK h
  obtain ⟨hi,ho⟩ := hs K hK h
  obtain ⟨hl,hf⟩ := hd K hK hi ho
  rw [← he]
  exact ⟨hl.trans hK.dlDensity_le,
    fun hn => lt_of_lt_of_le (hl.lt_of_ne (fun heq => hn (hf heq))) hK.dlDensity_le⟩

end
end Pessimal

