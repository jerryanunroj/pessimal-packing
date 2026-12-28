module
public import Certificate.Enclose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Pessimal.Cert
noncomputable section

theorem p_pos : 0 < (P : ℝ) := by norm_num [P]
theorem q_pos : 0 < (Q : ℝ) := by norm_num [Q]
theorem g_pos : 0 < (G : ℝ) := by norm_num [G]
theorem u_pos : 0 < (U : ℝ) := by norm_num [U]
theorem uu_eq : (UU : ℝ) = (U:ℝ)^2 := by norm_num [UU,U]
theorem u_eq : (U : ℝ) = 8 * Q * (G:ℝ) := by norm_num [U,Q,G]
theorem uu_pos : 0 < (UU : ℝ) := by rw [uu_eq]; exact sq_pos_of_pos u_pos

def Range.Holds (s : Range) (x : ℝ) : Prop := (s.lo:ℝ) ≤ x ∧ x ≤ (s.hi:ℝ)

theorem Range.Holds.ordered {s : Range} {x : ℝ} (h : s.Holds x) : s.lo ≤ s.hi := by
  exact_mod_cast h.1.trans h.2

theorem Range.Holds.neg {s : Range} {x : ℝ} (h : s.Holds x) : s.neg.Holds (-x) := by
  simpa [Holds,Range.neg] using And.intro h.2 h.1

theorem div_mul (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem mul_up (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ (up a b : ℝ) * b := by
  have h := div_mul (-a) hb
  rw [Int.cast_neg] at h
  rw [up,Int.cast_neg,neg_mul]
  linarith

theorem up_nonneg {a b : ℤ} (ha : 0 ≤ (a:ℝ)) (hb : 0 < b) : 0 ≤ (up a b : ℝ) :=
  nonneg_of_mul_nonneg_left (ha.trans (mul_up a hb)) (by exact_mod_cast hb : 0 < (b:ℝ))

theorem up_ge {x y : ℝ} {a b : ℤ} (hx : 0 ≤ x) (ha : x ≤ a)
    (hb : 0 < b) (hy : (b:ℝ) ≤ y) :
    x ≤ (up a b : ℝ) * y :=
  ha.trans ((mul_up a hb).trans (mul_le_mul_of_nonneg_left hy (up_nonneg (hx.trans ha) hb)))

theorem rounded_ratio {a b : Form} {x y : ℝ} {z : Dev} (hz : Cube z)
    (ha : a.Has z x) (hb : b.Has z y)
    (na : 0 ≤ a.lo) (pb : 0 < b.lo) :
    (ratio a b).Holds ((P:ℝ) * (x / y)) := by
  have ax := ha.lower hz
  have xa := ha.upper hz
  have by' := hb.lower hz
  have yb := hb.upper hz
  have x0 : 0 ≤ x := (show (0:ℝ) ≤ a.lo by exact_mod_cast na).trans ax
  have y0 : 0 < y := (show (0:ℝ) < b.lo by exact_mod_cast pb).trans_le by'
  have pb' : 0 < b.hi := by exact_mod_cast y0.trans_le yb
  let t := P * a.lin.c / b.lin.c
  let f := (a.mul P).add (b.mul (-t))
  have hf : f.Has z (x*P+y*(-t:ℤ)) := (ha.mul P).add (hb.mul (-t))
  have hfl := hf.lower hz
  have hfu := hf.upper hz
  rw [Int.cast_neg] at hfl hfu
  have hl : -((max 0 (-f.lo) : ℤ) : ℝ) ≤ x*P-y*t := by
    rw [Int.cast_max,Int.cast_zero,Int.cast_neg]
    linarith [le_max_right (0:ℝ) (-(f.lo:ℝ))]
  have hu : x*P-y*t ≤ ((max 0 f.hi : ℤ) : ℝ) := by
    rw [Int.cast_max,Int.cast_zero]
    linarith [le_max_right (0:ℝ) (f.hi:ℝ)]
  change (↑(max (P * a.lo / b.hi) (t - up (max 0 (-f.lo)) b.lo)) : ℝ) ≤ _ ∧
    _ ≤ (↑(min (up (P * a.hi) b.lo) (t + up (max 0 f.hi) b.lo)) : ℝ)
  rw [Int.cast_max,Int.cast_min,Int.cast_sub,Int.cast_add,← mul_div_assoc]
  refine ⟨max_le ?_ ?_,le_min ?_ ?_⟩
  · have h : 0 ≤ P * a.lo := mul_nonneg (by decide) na
    have hn : 0 ≤ ((P * a.lo / b.hi : ℤ) : ℝ) := by exact_mod_cast Int.ediv_nonneg h pb'.le
    rw [le_div_iff₀ y0]
    refine le_trans (mul_le_mul_of_nonneg_left yb hn) ((div_mul _ pb').trans ?_)
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_left ax p_pos.le
  · rw [le_div_iff₀ y0]
    have he := up_ge (show (0:ℝ) ≤ (↑(max 0 (-f.lo) : ℤ) : ℝ) by simp)
      le_rfl pb by'
    linarith
  · rw [div_le_iff₀ y0]
    apply up_ge (mul_nonneg p_pos.le x0) _ pb by'
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_left xa p_pos.le
  · rw [div_le_iff₀ y0]
    have he := up_ge (show (0:ℝ) ≤ (↑(max 0 f.hi : ℤ) : ℝ) by simp)
      le_rfl pb by'
    linarith

end
end Pessimal.Cert
