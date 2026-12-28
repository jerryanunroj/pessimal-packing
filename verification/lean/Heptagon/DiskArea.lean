module

public import Heptagon.Sample
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace Heptagon
noncomputable section
open MeasureTheory Real Metric

variable {R L : ℝ} {c z : ℂ}

theorem disk_volume (c : ℂ) (hr : 0 ≤ R) :
    volume (closedBall c R) = ENNReal.ofReal (π*R^2) := by
  rw [Complex.volume_closedBall,ENNReal.ofReal_mul Real.pi_pos.le,ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal,mul_comm]

theorem disk_expand (h : z ∈ closedBall c R) : square z L ⊆ closedBall c (R+2*L) := by
  intro x hx
  rw [mem_closedBall] at h ⊢
  linarith [dist_triangle x z c,square_dist hx]

theorem disk_shrink (h : z ∈ closedBall c (R-2*L)) : square z L ⊆ closedBall c R := by
  intro x hx
  rw [mem_closedBall] at h ⊢
  linarith [dist_triangle x z c,square_dist hx]

theorem covered_disk_real (A : PlanePacking) (c : ℂ) (hr : 0 ≤ R) :
    volume (A.covered ∩ closedBall c R) =
      ENNReal.ofReal (volume.real (A.covered ∩ closedBall c R)) := by
  rw [measureReal_def,ENNReal.ofReal_toReal]
  exact measure_ne_top_of_subset Set.inter_subset_right
    (by rw [disk_volume c hr]; exact ENNReal.ofReal_ne_top)

theorem PlanePacking.disk_upper (A : PlanePacking) (c : ℂ) (hr : 0 ≤ R) (hl : 0 ≤ L) :
    4*L^2 * volume.real (A.covered ∩ closedBall c R) ≤
      4*(L+5)^2*density * (π*(R+2*L)^2) := by
  have lower (z : ℂ) (hz : z ∈ A.covered ∩ closedBall c R) :
      ENNReal.ofReal (4*L^2) ≤ volume (closedBall c (R+2*L) ∩ square z L) := by
    rw [Set.inter_eq_self_of_subset_right (disk_expand hz.2),square_volume z hl]
  have upper (z : ℂ) (_ : z ∈ closedBall c (R+2*L)) :
      volume ((A.covered ∩ closedBall c R) ∩ square z L) ≤ ENNReal.ofReal (4*(L+5)^2*density) :=
    (measure_mono (Set.inter_subset_inter Set.inter_subset_left Set.Subset.rfl)).trans
      (A.covered_upper z hl)
  have sum := sample_estimate (A.covered_measurable.inter measurableSet_closedBall)
    measurableSet_closedBall lower upper
  have hd := density_pos
  rw [covered_disk_real A c hr,disk_volume c (show 0 ≤ R+2*L by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)] at sum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp sum

theorem disk_lower (c : ℂ) (hl : 3 ≤ L) (hr : 2*L ≤ R) :
    4*(L-3)^2*density * (π*(R-2*L)^2) ≤
      4*L^2 * volume.real (attaining.covered ∩ closedBall c R) := by
  have lower (z : ℂ) (hz : z ∈ closedBall c (R-2*L)) :
      ENNReal.ofReal (4*(L-3)^2*density) ≤
        volume ((attaining.covered ∩ closedBall c R) ∩ square z L) := by
    rw [Set.inter_assoc,Set.inter_eq_self_of_subset_right (disk_shrink hz)]
    exact covered_lower z hl
  have upper (z : ℂ) (_ : z ∈ attaining.covered ∩ closedBall c R) :
      volume (closedBall c (R-2*L) ∩ square z L) ≤ ENNReal.ofReal (4*L^2) := by
    rw [← square_volume z (by linarith : 0 ≤ L)]
    exact measure_mono Set.inter_subset_right
  have sum := sample_estimate measurableSet_closedBall
    (attaining.covered_measurable.inter measurableSet_closedBall) lower upper
  have hd := density_pos
  rw [covered_disk_real attaining c (by linarith : 0 ≤ R),disk_volume c (sub_nonneg.mpr hr),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)] at sum
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) measureReal_nonneg)).mp sum

end
end Heptagon
