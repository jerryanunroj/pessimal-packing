module

public import Near.Rotations

@[expose] public section

/- Location of the nominal chords on the four sides meeting the two
parallel half-length chords in the article's coordinate frame. -/
namespace Pessimal.Near
noncomputable section
open Heptagon Real Set
open scoped ComplexConjugate

theorem opposite_midpoint : ray m 3 (1/2) = -(u:ℂ) := by
  change (1-(1:ℝ)/2) • m 3 + ((1:ℝ)/2) • m 4 = _
  rw [m_four,m_three]
  apply Complex.ext <;> simp <;> ring

theorem trial_rotate (i : Fin 7) : trial m i (1/2) = m i * Seven.half := by
  rw [trial,rotate_ray,opposite_midpoint,Seven.half,d]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem trial_ne (i : Fin 7) : trial m i (1/2) ≠ 0 := by
  rw [trial_rotate]
  refine mul_ne_zero (norm_pos_iff.mp ((m_norm i).symm ▸ zero_lt_one)) ?_
  exact Seven.H_body.ne_zero_of_mem_frontier_sym Seven.half_direction

theorem ray_upper_right : ray m 1 a = Seven.topRight := by
  change (1-a) • m 1 + a • m 2 = _
  rw [m_one,m_two]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,a,c,Seven.topRight,X,Y]
  · linarith only [congrArg (fun x => (8*u^2+8*u-5)*x) u_cubic]
  · linarith only [congrArg (fun x => u*v*x) u_cubic]

theorem ray_upper_left : ray m 2 b = Seven.topLeft := by
  change (1-b) • m 2 + b • m 3 = _
  rw [m_two,m_three]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,b,c,Seven.topLeft,d,X,Y]
  · linarith only [congrArg (fun x => (4*u^2+2*u-7)*x) u_cubic]
  · linarith only [congrArg (fun x => v*(2*u+1)*x) u_cubic]

theorem ray_lower_left : ray m 4 (1-b) = conj Seven.topLeft := by
  rw [← ray_upper_left]
  change (1-(1-b)) • m 4 + (1-b) • m 5 = conj ((1-b) • m 2 + b • m 3)
  rw [sub_sub_cancel,m_four,m_five]
  simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,add_comm]

theorem ray_lower_right : ray m 5 (1-a) = conj Seven.topRight := by
  rw [← ray_upper_right]
  change (1-(1-a)) • m 5 + (1-a) • m 6 = conj ((1-a) • m 1 + a • m 2)
  rw [sub_sub_cancel,m_five,m_six]
  simp only [Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,add_comm]

private theorem horizontal_sum : Seven.topLeft + Seven.half = Seven.topRight := by
  apply Complex.ext <;> simp [Seven.topLeft,Seven.topRight,Seven.half_re,Seven.half_im]; ring

theorem top_eq (i : Fin 7) :
    ray m (i+2) b + trial m i (1/2) = ray m (i+1) a := by
  rw [rotate_ray,rotate_ray,ray_upper_left,ray_upper_right,trial_rotate,← mul_add,horizontal_sum]

theorem bottom_eq (i : Fin 7) :
    ray m (i+4) (1-b) + trial m i (1/2) = ray m (i+5) (1-a) := by
  have he : conj Seven.half = Seven.half := by apply Complex.ext <;> simp [Seven.half_im]
  rw [rotate_ray,rotate_ray,ray_lower_left,ray_lower_right,trial_rotate,← mul_add,
    ← horizontal_sum,map_add,he]

end
end Pessimal.Near

