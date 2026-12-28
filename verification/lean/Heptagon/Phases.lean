module

public import Heptagon.Reference

@[expose] public section

namespace Heptagon
noncomputable section
open Real

theorem t_pos : 0 < t := by linarith [t_bounds.1]
theorem u_pos : 0 < u := by linarith [u_rough]

/-- Equality modulo the angular spacing of consecutive normals. -/
def Same (x y : ℝ) := ∃ k : ℤ, x = y + k*(2*t)

namespace Same
variable {x y z w : ℝ}

@[refl] theorem refl (x : ℝ) : Same x x := ⟨0,by simp⟩

@[symm] theorem symm (h : Same x y) : Same y x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k,by rw [Int.cast_neg,hk]; ring⟩

theorem trans (h : Same x y) (g : Same y z) : Same x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨k+n,by rw [Int.cast_add,hk,hn]; ring⟩

theorem add (h : Same x y) (g : Same z w) : Same (x+z) (y+w) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨k+n,by rw [Int.cast_add,hk,hn]; ring⟩

theorem neg (h : Same x y) : Same (-x) (-y) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k,by rw [Int.cast_neg,hk]; ring⟩

theorem sub (h : Same x y) (g : Same z w) : Same (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem shift (x : ℝ) (n : ℤ) : Same (x+n*(2*t)) x := ⟨n,rfl⟩

end Same

theorem reduce_angle (x : ℝ) {h : ℝ} (hp : 0 < h) :
    ∃ k : ℤ, |x + k*(2*h)| ≤ h := by
  have hh : 0 < 2*h := by linarith
  let n := ⌊(x+h)/(2*h)⌋
  have hl : (↑n : ℝ)*(2*h) ≤ x+h := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hu : x+h < ((↑n : ℝ)+1)*(2*h) := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  refine ⟨-n,?_⟩
  rw [Int.cast_neg, abs_le]
  constructor <;> linarith

theorem representative (x : ℝ) : ∃ z : ℝ, Same z x ∧ |z| ≤ t := by
  obtain ⟨n,hn⟩ := reduce_angle x t_pos
  exact ⟨_,Same.shift x n,hn⟩

theorem cos_vertex (k : ℤ) : cos (t+k*(2*t)) ≤ u := by
  obtain ⟨n,hn⟩ := reduce_angle (t+k*(2*t)) Real.pi_pos
  let y := t+k*(2*t)+n*(2*π)
  have he : y = t+(↑(k+7*n) : ℝ)*(2*t) := by
    unfold y
    rw [← t_seven]
    push_cast
    ring
  have low : t ≤ |y| := by
    rw [he]
    rcases le_or_gt 0 (k+7*n) with h|h
    · have hs : (0:ℝ) ≤ (↑(k+7*n) : ℝ) := by exact_mod_cast h
      apply le_trans _ (le_abs_self _)
      linarith [mul_nonneg hs t_pos.le]
    · have hs : (↑(k+7*n) : ℝ) ≤ -1 := by
        exact_mod_cast (show k+7*n ≤ -1 by omega)
      apply le_trans _ (neg_le_abs _)
      linarith [mul_le_mul_of_nonneg_right hs t_pos.le]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi t_pos.le hn low
  rw [Real.cos_abs, Real.cos_add_int_mul_two_pi] at hh
  exact hh

theorem cos_vertex_neg (k : ℤ) : cos (-t+k*(2*t)) ≤ u := by
  rw [show -t+k*(2*t) = t + (↑(k-1) : ℝ)*(2*t) by push_cast; ring]
  exact cos_vertex _

end
end Heptagon
