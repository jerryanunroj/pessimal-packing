module

public import Packing.Strict
public import Packing.Family
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/- Interior persistence and dilation bounds under Hausdorff convergence.
The nearest-point interpolation below avoids requiring a smooth boundary. -/
namespace Pessimal
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K L : Set ℂ} {c y : ℂ} {r t : ℝ}

theorem Body.hausdorff_finite (hK : Body K) (hL : Body L) : hausdorffEDist K L ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hK.interior_nonempty.mono interior_subset) (hL.interior_nonempty.mono interior_subset)
    hK.compact.isBounded hL.compact.isBounded

theorem Body.mem_of_closedBall (hK : Body K) (hL : Body L)
    (hb : closedBall y r ⊆ K) (h : hausdorffDist K L < r) : y ∈ L := by
  have hr : 0 < r := hausdorffDist_nonneg.trans_lt h
  by_contra hy
  obtain ⟨q,hq,hmin⟩ := hL.compact.exists_isMinOn (hL.interior_nonempty.mono interior_subset)
    (show ContinuousOn (fun x => ‖y-x‖) L by fun_prop)
  have hd : 0 < ‖y-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  let a := r / ‖y-q‖
  let p := y + a • (y-q)
  have ha : 0 < a := div_pos hr hd
  have he : a * ‖y-q‖ = r := div_mul_cancel₀ r hd.ne'
  have hp : p ∈ K := hb (by
    rw [mem_closedBall,dist_eq_norm,show p-y = a • (y-q) by unfold p; abel,
      norm_smul,Real.norm_of_nonneg ha.le,he])
  obtain ⟨s,hs,hps⟩ := exists_dist_lt_of_hausdorffDist_lt hp h (hK.hausdorff_finite hL)
  rw [dist_eq_norm] at hps
  have ha' : 0 < 1+a := by linarith
  let b := (1+a)⁻¹
  have hb' : 0 < b := inv_pos.mpr ha'
  have ht : b*a+b = 1 := by unfold b; field_simp; ring
  have hu := hmin (hL.convex hq hs (mul_nonneg hb'.le ha.le) hb'.le ht)
  have heq : y - ((b*a) • q + b • s) = b • (p-s) := by
    unfold p
    rw [smul_sub,smul_add,smul_smul,smul_sub]
    nth_rw 1 [← one_smul ℝ y,← ht,add_smul]
    abel
  change ‖y-q‖ ≤ ‖y - ((b*a) • q + b • s)‖ at hu
  rw [heq,norm_smul,Real.norm_of_nonneg hb'.le] at hu
  have hsm : b*a < 1 := by linarith
  have hw := mul_lt_mul_of_pos_left hps hb'
  rw [← he,← mul_assoc] at hw
  exact (lt_irrefl _) (hu.trans_lt (hw.trans (mul_lt_of_lt_one_left hd hsm)))

theorem Body.contract_ball (hK : Body K) (hb : closedBall c r ⊆ K)
    (ht : 0 ≤ t) (ht' : t < 1) {x : ℂ} (hx : x ∈ K) :
    closedBall (c-t • c + t • x) ((1-t)*r) ⊆ K := by
  intro y hy
  have hp : 0 < 1-t := by linarith
  let q := (1-t)⁻¹ • (y-t • x)
  have heq : (1-t) • q + t • x = y := by unfold q; rw [smul_inv_smul₀ hp.ne',sub_add_cancel]
  have hq : q ∈ closedBall c r := by
    rw [mem_closedBall,dist_eq_norm,← mul_le_mul_iff_right₀ hp,← Real.norm_of_nonneg hp.le,
      ← norm_smul]
    rw [mem_closedBall,dist_eq_norm] at hy
    rw [Real.norm_of_nonneg hp.le,smul_sub,
      show (1-t) • q = y-t • x by rw [← heq,add_sub_cancel_right],sub_smul,one_smul,
      show y-t • x - (c - t • c) = y - (c - t • c + t • x) by abel]
    exact hy
  rw [← heq]
  exact hK.convex (hb hq) hx hp.le ht (by ring)

theorem Body.hausdorff_inner (hK : Body K) (hL : Body L)
    (hb : closedBall c r ⊆ K) (ht : 0 ≤ t) (ht' : t < 1)
    (h : hausdorffDist K L < (1-t)*r) :
    MapsTo (fun x => c-t • c+t • x) K L :=
  fun _ hx => hK.mem_of_closedBall hL (hK.contract_ball hb ht ht' hx) h

theorem Body.hausdorff_outer (hK : Body K) (hL : Body L)
    (hb : closedBall c r ⊆ K) (ht : 0 ≤ t) (ht' : t < 1)
    (h : hausdorffDist K L < (1-t)*r) :
    MapsTo (fun x => c-t • c+t • x) L K := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx h (hK.hausdorff_finite hL)
  apply hK.contract_ball hb ht ht' hy
  rw [mem_closedBall,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg ht,← dist_eq_norm,dist_comm x y]
  exact (mul_le_of_le_one_left dist_nonneg ht'.le).trans hxy.le

end
end Pessimal

