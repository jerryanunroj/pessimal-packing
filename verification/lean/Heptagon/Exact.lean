module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/- Exact constants and rational isolating intervals. -/
namespace Heptagon
noncomputable section
open Real

def t : ℝ := π/7
def u : ℝ := cos t
def v : ℝ := sin t
def d : ℝ := 1+u
def X : ℝ := -6*u^2 + 7*u/2 + 11/4
def Y : ℝ := v*(10*u^2-u-7/2)
def critical : ℝ := d*Y/2
def density : ℝ := 2/97 * (-111+492*u-356*u^2)

theorem t_bounds : 44879/100000 < t ∧ t < 44880/100000 := by
  unfold t
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem u_rough : 4/5 < u := by
  have h : |t| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [t_bounds.1,t_bounds.2]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [sq_abs] at h2
  have e := (abs_le.mp (Real.cos_bound (by linarith : |t| ≤ 1))).1
  unfold u
  linarith

theorem v_pos : 0 < v :=
  Real.sin_pos_of_pos_of_lt_pi (by unfold t; linarith [Real.pi_pos])
    (by unfold t; linarith [Real.pi_pos])

theorem u_cubic : 8*u^3-4*u^2-4*u+1 = 0 := by
  have h : cos (2*(2*t)) = -cos (3*t) := by
    rw [show 2*(2*t) = π-3*t by unfold t; ring, cos_pi_sub]
  rw [cos_two_mul,cos_two_mul,cos_three_mul] at h
  have hh : (u+1)*(8*u^3-4*u^2-4*u+1) = 0 := by
    unfold u
    linarith
  exact (mul_eq_zero.mp hh).resolve_left (by linarith [u_rough])

private def polynomial (a : ℝ) := 8*a^3-4*a^2-4*a+1

private theorem poly_mono {a b : ℝ} (ha : 4/5 ≤ a) (hb : 4/5 ≤ b) :
    polynomial a < polynomial b → a < b := by
  have h : 0 < 8*(a^2+a*b+b^2)-4*(a+b)-4 := by
    nlinarith [sq_nonneg (a-4/5), sq_nonneg (b-4/5),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  intro hp
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ h.le
  unfold polynomial at hp
  linarith

theorem u_bounds :
    9009688679024/10000000000000 < u ∧ u < 9009688679025/10000000000000 := by
  have h : polynomial u = 0 := u_cubic
  constructor
  · apply poly_mono (by norm_num) u_rough.le
    rw [h]
    norm_num [polynomial]
  · apply poly_mono u_rough.le (by norm_num)
    rw [h]
    norm_num [polynomial]

theorem u2_bounds :
    (9009688679024/10000000000000)^2 < u^2 ∧ u^2 < (9009688679025/10000000000000)^2 := by
  have h : 0 ≤ u := by linarith [u_rough]
  exact ⟨(sq_lt_sq₀ (by norm_num) h).mpr u_bounds.1,
    (sq_lt_sq₀ h (by norm_num)).mpr u_bounds.2⟩

theorem v_sq : v^2 = 1-u^2 := Real.sin_sq t

theorem v_bounds :
    433883739117/1000000000000 < v ∧ v < 433883739118/1000000000000 := by
  constructor
  · apply (sq_lt_sq₀ (by norm_num) v_pos.le).mp
    linarith [v_sq,u2_bounds.2]
  · apply (sq_lt_sq₀ v_pos.le (by norm_num)).mp
    linarith [v_sq,u2_bounds.1]

theorem critical_eq : critical = v*(14*u^2+u/2-19/4)/2 := by
  unfold critical d Y
  have h := congrArg (fun x : ℝ => v*x) u_cubic
  linarith

theorem critical_bounds :
    153267544467/100000000000 < critical ∧ critical < 153267544469/100000000000 := by
  have l : 7 < 14*u^2+u/2-19/4 := by
    linarith [u2_bounds.1,u_bounds.1]
  have l' : 14*(9009688679024/10000000000000)^2 +
      (9009688679024/10000000000000)/2 - 19/4 < 14*u^2+u/2-19/4 := by
    linarith [u2_bounds.1,u_bounds.1]
  have h' : 14*u^2+u/2-19/4 < 14*(9009688679025/10000000000000)^2 +
      (9009688679025/10000000000000)/2 - 19/4 := by
    linarith [u2_bounds.2,u_bounds.2]
  rw [critical_eq]
  have hl := mul_le_mul v_bounds.1.le l'.le (by norm_num) v_pos.le
  have hu := mul_le_mul v_bounds.2.le h'.le (by linarith) (by norm_num)
  constructor <;> linarith

end
end Heptagon
