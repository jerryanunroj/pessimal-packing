module

public import Packing.Regular

@[expose] public section

/- The dilate-sandwich version of the local double-lattice theorem. -/
namespace Pessimal
noncomputable section
open Set Metric

theorem Body.sandwich_hausdorff {G : Set ℂ} (h : Body G) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ K : Set ℂ,
      (fun x => (1-ε) • x) '' G ⊆ K → K ⊆ (fun x => (1+ε) • x) '' G →
      hausdorffDist K G < η := by
  obtain ⟨R,hR⟩ := h.compact.isBounded.subset_closedBall 0
  let M := |R|+1
  have hM : 0 < M := by unfold M; positivity
  let ε := min (1/2) (η/2/M)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (half_pos hη) hM)
  have hε' : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have he (z : ℂ) (hz : z ∈ G) : ‖ε • z‖ ≤ η/2 := by
    have hZ := hR hz
    rw [mem_closedBall,dist_zero_right] at hZ
    have hu : ‖z‖ ≤ M := hZ.trans (by unfold M; linarith [le_abs_self R])
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left hu hε.le).trans
      ((le_div_iff₀ hM).mp (min_le_right _ _))
  refine ⟨ε,hε,hε',?_⟩
  intro K hi ho
  apply lt_of_le_of_lt _ (half_lt_self hη)
  apply hausdorffDist_le_of_mem_dist (half_pos hη).le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := ho hx
    refine ⟨y,hy,?_⟩
    dsimp only
    rw [dist_eq_norm,add_smul,one_smul,add_sub_cancel_left]
    exact he y hy
  · intro x hx
    refine ⟨_,hi (mem_image_of_mem _ hx),?_⟩
    rw [dist_eq_norm,sub_smul,one_smul,sub_sub_cancel]
    exact he x hx

theorem Seven.IsRegularHeptagon.localDouble {G : Set ℂ} (h : Seven.IsRegularHeptagon G) :
    LocalDouble G := by
  obtain ⟨η,hη,hL⟩ := Seven.local_double_all h
  obtain ⟨ε,hε,hε',hs⟩ := h.body.sandwich_hausdorff hη
  refine ⟨ε,hε,hε',?_⟩
  intro K hK hi ho
  obtain ⟨hl,he⟩ := hL K hK (hs K hi ho)
  exact ⟨hl,fun hh => he.mp hh.symm⟩

theorem Seven.local_Kallus : LocalDouble Seven.H := Seven.isRegular_H.localDouble

end
end Pessimal
