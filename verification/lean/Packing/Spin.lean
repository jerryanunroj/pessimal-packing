module

public import Packing.Star

@[expose] public section

/- The seventh power of a unit vector records a heptagon's phase.
For the two sloping sides the seventh powers distinguish both the length
and the side of the horizontal line. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Real

def spin (θ : ℝ) : ℂ := (unit θ)^7

theorem spin_eq (θ : ℝ) : spin θ = unit (7*θ) := by
  have he (x : ℝ) : unit x = Complex.exp (x*Complex.I) := by
    apply Complex.ext <;> simp [unit]
  rw [spin,he,he,← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem spin_add_t (θ : ℝ) : spin (θ+t) = -spin θ := by
  rw [spin_eq,spin_eq,mul_add,t_seven]
  apply Complex.ext <;> simp [unit]

theorem spin_iff {α β : ℝ} : spin α = spin β ↔ Same α β := by
  rw [spin_eq,spin_eq]
  constructor
  · intro he
    have hc := congrArg Complex.re he
    have hs := congrArg Complex.im he
    change cos (7*α) = cos (7*β) at hc
    change sin (7*α) = sin (7*β) at hs
    have h : cos (7*α-7*β) = 1 := by
      rw [cos_sub,hc,hs]
      linarith [sin_sq_add_cos_sq (7*β)]
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp h
    refine ⟨k,?_⟩
    rw [← t_seven] at hk
    linarith
  · rintro ⟨k,hk⟩
    rw [show 7*α = 7*β + k*(2*π) by rw [hk,← t_seven]; ring]
    apply Complex.ext <;> simp [unit,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem same_copy {α β : ℝ} (h : Same α β) (p : Pt) :
    closedCopy α p = closedCopy β p := by
  obtain ⟨k,hk⟩ := h
  have he (j : ℤ) (z : ℂ) : axes α p j z = axes β p (j-k) z := by
    unfold axes
    rw [show -α + j*(2*t) = -β + ((j-k:ℤ):ℝ)*(2*t) by rw [hk]; push_cast; ring]
  ext z
  constructor
  · intro h j
    have h' := h (j+k)
    rwa [he,add_sub_cancel_right] at h'
  · intro h j
    rw [he]
    exact h _

/-- Directed side from a base endpoint to the apex, in model coordinates.
The first bit chooses the right endpoint, the second the upper apex. -/
def run (right : Bool) : ℝ := if right then X-d else X

def slopeVec (right up : Bool) : ℂ := ⟨run right,if up then Y else -Y⟩

def baseVec (right : Bool) : ℂ := if right then -d else d

theorem leg_eq (up : Bool) : slopeVec true up = slopeVec false up - d := by
  apply Complex.ext <;> simp [slopeVec,run]

theorem X_range : 103/100 < X ∧ X < 104/100 := by
  unfold X
  constructor <;> linarith [u_bounds.1,u_bounds.2,u2_bounds.1,u2_bounds.2]

theorem Y_range : 160/100 < Y ∧ Y < 162/100 := by
  have ha : 371/100 < 10*u^2-u-7/2 := by linarith [u_bounds.2,u2_bounds.1]
  have hb : 373/100 > 10*u^2-u-7/2 := by linarith [u_bounds.1,u2_bounds.2]
  unfold Y
  exact ⟨by linarith [mul_le_mul v_bounds.1.le ha.le (by norm_num) v_pos.le],
    by linarith [mul_le_mul v_bounds.2.le hb.le (by linarith) (by norm_num)]⟩

theorem run_sq (right : Bool) : 73/100 ≤ (run right)^2 ∧ (run right)^2 ≤ 109/100 := by
  have hlo := X_range.1
  have hhi := X_range.2
  have hd := d_bounds
  cases right
  · simp only [run,Bool.false_eq_true,ite_false]
    constructor <;> nlinarith
  · simp only [run,ite_true]
    have lo : 86/100 ≤ d-X := by linarith
    have hi : d-X ≤ 88/100 := by linarith
    constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 86/100) lo 2,
      pow_le_pow_left₀ (show 0 ≤ d-X by linarith) hi 2]

theorem Y_sq : 256/100 ≤ Y^2 ∧ Y^2 ≤ 263/100 := by
  constructor <;> nlinarith [Y_range.1,Y_range.2]

theorem slope_norm_sq (right up : Bool) : ‖slopeVec right up‖^2 = (run right)^2 + Y^2 := by
  cases up <;> simp [slopeVec,Complex.sq_norm,Complex.normSq_apply] <;> ring

theorem slope_ne (right up : Bool) : slopeVec right up ≠ 0 := by
  intro h
  have e := slope_norm_sq right up
  rw [h,norm_zero] at e
  linarith [Y_sq.1,(run_sq right).1]

theorem slope_short (right up : Bool) : ‖slopeVec right up‖ < 2 := by
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [slope_norm_sq]
  linarith [Y_sq.2,(run_sq right).2]


private theorem seventh_im (z : ℂ) :
    (z^7).im = z.im * (7 * (z.re^2)^3 +
      z.im^2 * (z.re^2 * (21*z.im^2 - 35*z.re^2) - (z.im^2)^2)) := by
  simp only [pow_succ, pow_zero, Complex.mul_im, Complex.mul_re,Complex.one_im,Complex.one_re]
  ring

theorem slope_phase (right : Bool) :
    0 < ((slopeVec right true)^7).im ∧ ((slopeVec right false)^7).im < 0 := by
  have hx := run_sq right
  have hy := Y_sq
  let x := run right
  have h1 : 15 ≤ 21*Y^2-35*x^2 := by unfold x; linarith
  have h2 : (Y^2)^2 < 7 := by nlinarith [pow_le_pow_left₀ (sq_nonneg _) hy.2 2]
  have h3 : 0 < x^2 * (21*Y^2-35*x^2) - (Y^2)^2 := by
    have hb := mul_le_mul hx.1 h1 (by norm_num) (sq_nonneg x)
    change 73/100 * 15 ≤ x^2 * (21*Y^2-35*x^2) at hb
    linarith
  have hh : 0 < 7 * (x^2)^3 + Y^2 * (x^2 * (21*Y^2-35*x^2) - (Y^2)^2) :=
    add_pos_of_nonneg_of_pos (by positivity) (mul_pos (pow_pos Y_pos _) h3)
  rw [seventh_im,seventh_im]
  simp only [slopeVec,ite_true,Bool.false_eq_true,ite_false,neg_sq]
  exact ⟨mul_pos Y_pos hh,mul_neg_of_neg_of_pos (neg_neg_of_pos Y_pos) hh⟩

theorem slope_pow_inj {i j k l : Bool}
    (he : (slopeVec i j)^7 = (slopeVec k l)^7) : i = k ∧ j = l := by
  have h := congrArg norm he
  rw [norm_pow,norm_pow] at h
  have h' := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 7 ≠ 0)).mp h
  have h2 := congrArg (fun z : ℝ => z^2) h'
  simp only [slope_norm_sq] at h2
  have hn : (run false)^2 ≠ (run true)^2 := by
    simp only [run,Bool.false_eq_true,ite_false,ite_true]
    intro hh
    have hx : 0 < 2*X-d := by linarith [X_range.1,d_bounds.2]
    linarith [mul_pos d_pos hx]
  constructor
  · cases i <;> cases k <;> first | rfl | exfalso; apply hn; linarith
  · have hm := congrArg Complex.im he
    cases j <;> cases l <;> first | rfl | exfalso; linarith [slope_phase i,slope_phase k]

theorem slope_unique {i j k l : Bool} {τ σ : ℂ}
    (hp : τ ≠ 0) (hs : τ^7 = σ^7)
    (he : τ * slopeVec i j = σ * slopeVec k l) : i = k ∧ j = l ∧ τ = σ := by
  have h := congrArg (fun z : ℂ => z^7) he
  simp only [mul_pow,← hs] at h
  obtain ⟨rfl,rfl⟩ := slope_pow_inj (mul_left_cancel₀ (pow_ne_zero _ hp) h)
  exact ⟨rfl,rfl,mul_right_cancel₀ (slope_ne _ _) he⟩

end
end Pessimal.Seven

