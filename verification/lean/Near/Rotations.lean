module

public import Near.Nominal
public import Near.Horizontal
public import Near.Rays

@[expose] public section

/- Rotation of the nominal seven-point hull. -/
namespace Pessimal.Near
noncomputable section
open Heptagon Real Set
open scoped ComplexConjugate

theorem hull : convexHull ℝ (range m) = Seven.H := by
  rw [Seven.H_explicit]
  congr 1
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨(i.val:ℤ),⟨by omega,by omega⟩,?_⟩
    push_cast
    rfl
  · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
    refine ⟨⟨j.toNat,by omega⟩,?_⟩
    have he : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
    change unit (2*(j.toNat:ℝ)*t) = _
    rw [he]
    rfl

theorem m_zero : m 0 = 1 := by
  change unit (2*((0:ℕ):ℝ)*t) = 1
  apply Complex.ext <;> simp [unit]

theorem m_norm (i : Fin 7) : ‖m i‖ = 1 := unit_norm _

theorem norm (i : Fin 7) : ‖m i‖ ≤ 1 := (m_norm i).le

theorem m_add (i j : Fin 7) : m (i+j) = m i * m j := by
  let n := (i.val+j.val)/7
  have hr : ((i+j).val:ℝ) + 7*(n:ℝ) = i.val + (j.val:ℝ) := by
    rw [Fin.val_add]
    exact_mod_cast Nat.mod_add_div (i.val+j.val) 7
  have e : 2*(i.val:ℝ)*t + 2*(j.val:ℝ)*t =
      2*((i+j).val:ℝ)*t + (n:ℝ)*(2*π) := by
    rw [← t_seven]
    linarith [congrArg (fun x : ℝ => x*t) hr]
  rw [m,m,m,unit_mul,e]
  apply Complex.ext <;> simp only [unit,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]

theorem m_conj (i : Fin 7) : conj (m i) = m (-i) := by
  have hp : m i ≠ 0 := norm_pos_iff.mp ((m_norm i).symm ▸ zero_lt_one)
  apply mul_left_cancel₀ hp
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,m_norm,← m_add,add_neg_cancel,m_zero]
  simp

theorem m_cancel (i : Fin 7) (z : ℂ) : m (-i) * (m i * z) = z := by
  rw [← mul_assoc,← m_add,neg_add_cancel,m_zero,one_mul]

theorem m_cancel' (i : Fin 7) (z : ℂ) : m i * (m (-i) * z) = z := by
  rw [← mul_assoc,← m_add,add_neg_cancel,m_zero,one_mul]

theorem det_rotate (i : Fin 7) (x y : ℂ) : det (m i*x) (m i*y) = det x y := by
  have he : det (m i*x) (m i*y) = Complex.normSq (m i) * det x y := by
    simp only [det,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring
  rw [he,Complex.normSq_eq_norm_sq,m_norm,one_pow,one_mul]

theorem rotate_mem (i : Fin 7) {z : ℂ} (hz : z ∈ Seven.H) : m i * z ∈ Seven.H := by
  let f := LinearMap.mul ℝ ℂ (m i)
  have hh : range m ⊆ f ⁻¹' Seven.H := by
    rintro _ ⟨j,rfl⟩
    change m i * m j ∈ Seven.H
    rw [← m_add,← hull]
    exact subset_convexHull ℝ _ (mem_range_self _)
  rw [← hull] at hz
  exact convexHull_min hh (Seven.H_body.convex.linear_preimage f) hz

theorem rotate_ray (i j : Fin 7) (s : ℝ) : ray m (i+j) s = m i * ray m j s := by
  rw [ray,ray,mix,mix,add_assoc,m_add,m_add]
  simp only [Complex.real_smul]
  ring


theorem m_one : m 1 = ⟨2*u^2-1,2*v*u⟩ := by
  change unit (2*((1:ℕ):ℝ)*t) = _
  apply Complex.ext <;> simp [unit,cos_two_mul,sin_two_mul,u,v]

theorem m_two : m 2 = ⟨-(4*u^3-3*u),v*(4*u^2-1)⟩ := by
  change unit (2*((2:ℕ):ℝ)*t) = _
  rw [show 2*((2:ℕ):ℝ)*t = π-3*t by push_cast; linarith [t_seven]]
  apply Complex.ext
  · change cos (π-3*t) = _
    rw [cos_pi_sub,cos_three_mul]
    rfl
  · change sin (π-3*t) = _
    rw [sin_pi_sub,sin_3t]

theorem m_three : m 3 = ⟨-u,v⟩ := by
  change unit (2*((3:ℕ):ℝ)*t) = _
  rw [show 2*((3:ℕ):ℝ)*t = π-t by push_cast; linarith [t_seven]]
  apply Complex.ext <;> simp [unit,cos_pi_sub,sin_pi_sub,u,v]

theorem m_four : m 4 = conj (m 3) := (m_conj 3).symm
theorem m_five : m 5 = conj (m 2) := (m_conj 2).symm
theorem m_six : m 6 = conj (m 1) := (m_conj 1).symm

theorem det_step (i j : Fin 7) : det (m i) (m (i+j)) = (m j).im := by
  rw [m_add]
  have h := det_rotate i 1 (m j)
  simpa [det] using h

theorem base_m (i : Fin 7) : base m i = 2*v*u := by
  rw [base,det_step,m_one]

theorem twice_m : twice m = 2*(7*u*v) := by
  simp [twice,base_m]
  ring

theorem ordered : Ordered m := by
  intro i
  have h2 : 0 < v*(4*u^2-1) := mul_pos v_pos (by linarith [u2_bounds.1])
  rw [base_m,det_step,det_step,m_two,m_three]
  exact ⟨mul_pos (mul_pos (by norm_num) v_pos) u_pos,h2,v_pos⟩

theorem orient : 0 < det (m 2 - m 0) (m 5 - m 0) := by
  have he : det (m 2-m 0) (m 5-m 0) = det (m 0) (m 2) + det (m 2) (m 5) + det (m 5) (m 0) := by
    simp only [det,Complex.sub_re,Complex.sub_im]; ring
  rw [he]
  exact add_pos (add_pos (ordered 0).2.1 (ordered 2).2.2) (ordered 5).2.1


theorem strict_re {i : Fin 7} (hi : i ≠ 0) : (m i).re < 1 := by
  have hp : (0:ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have hu : (i.val:ℝ) < 7 := by exact_mod_cast i.isLt
  have hx : 0 < 2*(i.val:ℝ)*t := mul_pos (mul_pos two_pos hp) t_pos
  have hy : 2*(i.val:ℝ)*t < 2*π := by linarith [mul_lt_mul_of_pos_right hu t_pos,t_seven]
  change cos (2*(i.val:ℝ)*t) < 1
  exact lt_of_le_of_ne (cos_le_one _) (fun he =>
    hx.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hy).mp he))

private theorem exposure_score (i j : Fin 7) :
    det (m j) (m (i+3)-m (i+4)) = (m (j-i)).re * (2*v) := by
  have he : m j = m i*m (j-i) := by rw [← m_add,add_sub_cancel]
  rw [he,m_add i 3,m_add i 4,← mul_sub,det_rotate,m_four,m_three]
  simp only [det,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

theorem exposed (i j : Fin 7) (hne : j ≠ i) :
    det (m j) (m (i+3)-m (i+4)) < det (m i) (m (i+3)-m (i+4)) := by
  rw [exposure_score,exposure_score,sub_self,m_zero,Complex.one_re]
  exact mul_lt_mul_of_pos_right (strict_re (sub_ne_zero.mpr hne)) (mul_pos two_pos v_pos)

private theorem side_zero {z : ℂ} (hz : z ∈ Seven.H) : det z (m 1-1) ≤ 2*v*u := by
  have hh := Seven.mem_H.mp hz 0
  simp only [Int.cast_zero,zero_mul,sub_zero,show cos t = u from rfl,
    show sin t = v from rfl] at hh
  rw [m_one]
  simp only [det,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_pos two_pos v_pos).le,
    congrArg (fun x => z.im*x) v_sq]

theorem lines (i : Fin 7) (z : ℂ) (hz : z ∈ convexHull ℝ (range m)) :
    det z (side m i) ≤ base m i := by
  have hx := rotate_mem (-i) (hull ▸ hz)
  rw [side,m_add,base_m,show m i*m 1-m i = m i*(m 1-1) by ring]
  have h := det_rotate i (m (-i)*z) (m 1-1)
  rw [m_cancel'] at h
  exact h.trans_le (side_zero hx)

end
end Pessimal.Near

