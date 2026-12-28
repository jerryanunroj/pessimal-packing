module

public import Heptagon.Packing

@[expose] public section

namespace Heptagon
noncomputable section
open Real

def shiftIndex (p q r : Pt) : ℤ :=
  Classical.choose (reduce_angle (arg p q+π-arg q r) Real.pi_pos)

/-- The angle at the middle argument, when the triangle is direct. -/
def theta (p q r : Pt) := arg p q+π-arg q r+shiftIndex p q r*(2*π)

theorem theta_bound (p q r : Pt) : |theta p q r| ≤ π :=
  Classical.choose_spec (reduce_angle (arg p q+π-arg q r) Real.pi_pos)

theorem sin_theta {p q r : Pt} (h : 0 < turn p q r) :
    len p q * len q r * sin (theta p q r) = turn p q r := by
  obtain ⟨a,b,_⟩ := turn_ne h
  have e : turn p q r = (q.x-p.x)*(r.y-q.y) - (q.y-p.y)*(r.x-q.x) := by unfold turn; ring
  rw [e,(arg_eq a).1,(arg_eq a).2,(arg_eq b).1,(arg_eq b).2,
    theta,Real.sin_add_int_mul_two_pi,Real.sin_sub,Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem cos_theta {p q r : Pt} (h : 0 < turn p q r) :
    len p q * len q r * cos (theta p q r) = inner q p r := by
  obtain ⟨a,b,_⟩ := turn_ne h
  have e : inner q p r = -((q.x-p.x)*(r.x-q.x)+(q.y-p.y)*(r.y-q.y)) := by unfold inner; ring
  rw [e,(arg_eq a).1,(arg_eq a).2,(arg_eq b).1,(arg_eq b).2,
    theta,Real.cos_add_int_mul_two_pi,Real.cos_sub,Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem theta_range {p q r : Pt} (h : 0 < turn p q r) :
    0 < theta p q r ∧ theta p q r < π := by
  have h1 := (sin_theta h).trans_gt h
  have h2 := pos_of_mul_pos_right h1 (mul_nonneg (len_nonneg _ _) (len_nonneg _ _))
  obtain ⟨hl,hu⟩ := abs_le.mp (theta_bound p q r)
  constructor
  · by_contra! hn
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn hl).not_gt h2
  · exact hu.lt_of_ne (by intro he; rw [he,Real.sin_pi] at h2; exact lt_irrefl _ h2)

theorem ccw {p q r : Pt} (h : 0 < turn p q r) : 0 < turn q r p := by
  rw [turn_cycle]
  exact h

theorem theta_sum {p q r : Pt} (h : 0 < turn p q r) :
    theta p q r + theta q r p + theta r p q = π := by
  have e := theta_range h
  have f := theta_range (ccw h)
  have g := theta_range (ccw (ccw h))
  let k := shiftIndex p q r + shiftIndex q r p + shiftIndex r p q
  have he : theta p q r + theta q r p + theta r p q = 3*π + k*(2*π) := by
    unfold k theta
    push_cast
    ring
  have hk : k = -1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lo|hi
    · have l : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      linarith [mul_le_mul_of_nonneg_right l Real.pi_pos.le, Real.pi_pos]
    · have l : (0:ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
      linarith [mul_nonneg l Real.pi_pos.le]
  rw [hk] at he
  push_cast at he
  linarith

end
end Heptagon
