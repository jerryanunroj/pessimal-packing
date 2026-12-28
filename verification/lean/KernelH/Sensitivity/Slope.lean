module

public import KernelH.Sensitivity.Interpolation

@[expose] public section

/- On the edge b = 0 the indices 3 and 2 are the ordinary coefficients
of a³c⁴ and a²c⁵. We use their recovered quadratics to bound μ. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Set

private theorem sample_values :
    Bounds (P 3 0) (-2543820) (-2543810) ∧
    Bounds (P 3 (1/2)) 331800 331810 ∧
    Bounds (P 3 1) 1373990 1374000 ∧
    Bounds (P 2 0) 983040 983050 ∧
    Bounds (P 2 (1/2)) 39240 39250 ∧
    Bounds (P 2 1) (-1286120) (-1286110) := by
  simp only [P,sample_zero,sample_mid,sample_one]
  exact sample_bounds

theorem slope_parameters :
    quadratic 3 < 0 ∧ quadratic 2 < 0 ∧ 0 < 100*linear 3 + 84*quadratic 3 ∧ linear 2 < 0 := by
  have h := sample_values
  norm_num [Bounds] at h
  obtain ⟨⟨_,ha⟩,⟨hb,_⟩,⟨hc,hd⟩,⟨he,hf⟩,⟨hg,hh⟩,⟨hi,hj⟩⟩ := h
  unfold linear quadratic
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem slope_cutoffs :
    P 3 (42/100) < -5/1000 ∧ P 2 (52/100) < -6/1000 := by
  have h := sample_values
  norm_num [Bounds] at h
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,⟨he,hf⟩,⟨hg,hh⟩,⟨hi,hj⟩,⟨hk,hl⟩⟩ := h
  rw [P_interpolation 3 (42/100),P_interpolation 2 (52/100)]
  unfold interpolate
  constructor <;> linarith

theorem slope_midpoint :
    39/1000 < P 3 (1/2) ∧ 39/1000 < P 2 (1/2) := by
  have h := sample_values
  norm_num [Bounds] at h
  exact ⟨by linarith only [h.2.1.1],by linarith only [h.2.2.2.2.1.1]⟩

private theorem strict_concave {i : ℕ} (h : quadratic i < 0) :
    StrictConcaveOn ℝ univ (P i) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hne a b ha hb hab
  simp only [smul_eq_mul]
  have he : P i (a*x+b*y) - (a*P i x+b*P i y) = -quadratic i*a*b*(x-y)^2 := by
    rw [P_quadratic i (a*x+b*y),P_quadratic i x,P_quadratic i y,
      show a = 1-b by linarith only [hab]]
    ring
  rw [← sub_pos,he]
  exact mul_pos (mul_pos (mul_pos (neg_pos.mpr h) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem slope_concavity :
    StrictConcaveOn ℝ univ (P 3) ∧ StrictConcaveOn ℝ univ (P 2) :=
  ⟨strict_concave slope_parameters.1,strict_concave slope_parameters.2.1⟩

private theorem P_sub (i : ℕ) (x y : ℝ) :
    P i y - P i x = (y-x)*(linear i+(x+y)*quadratic i) := by
  rw [P_quadratic i y,P_quadratic i x]
  ring

theorem slope_increasing : StrictMonoOn (P 3) (Iic (42/100)) := by
  intro x hx y hy hxy
  rw [← sub_pos,P_sub]
  apply mul_pos (sub_pos.mpr hxy)
  have hm := mul_le_mul_of_nonpos_right (add_le_add (mem_Iic.mp hx) (mem_Iic.mp hy))
    slope_parameters.1.le
  linarith only [hm,slope_parameters.2.2.1]

theorem slope_decreasing : StrictAntiOn (P 2) (Ici 0) := by
  intro x hx y hy hxy
  rw [← sub_neg,P_sub]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr hxy)
  have hm := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (mem_Ici.mp hx) (mem_Ici.mp hy))
    slope_parameters.2.1.le
  exact add_neg_of_neg_of_nonpos slope_parameters.2.2.2 hm

theorem slope_exclusions {μ : ℝ} :
    (μ ≤ 42/100 → P 3 μ < -5/1000) ∧ (52/100 ≤ μ → P 2 μ < -6/1000) := by
  constructor
  · intro h
    exact (slope_increasing.monotoneOn h le_rfl h).trans_lt slope_cutoffs.1
  · intro h
    have hp : 0 ≤ (52/100:ℝ) := by norm_num
    exact (slope_decreasing.antitoneOn hp (hp.trans h) h).trans_lt slope_cutoffs.2

/-- Nonnegativity on just the two specified coefficients forces the
middle slope parameter μ into the open interval (0.42,0.52). -/
theorem slope_necessary {μ : ℝ}
    (h₃ : 0 ≤ coeff (starPoly μ) 3) (h₂ : 0 ≤ coeff (starPoly μ) 2) :
    42/100 < μ ∧ μ < 52/100 := by
  change 0 ≤ P 3 μ at h₃
  change 0 ≤ P 2 μ at h₂
  exact ⟨lt_of_not_ge fun h => by linarith only [h₃,slope_exclusions.1 h],
    lt_of_not_ge fun h => by linarith only [h₂,slope_exclusions.2 h]⟩

end
end Heptagon.ShortEdge.Sensitivity
