module

public import Near.Contacts

@[expose] public section

/- Every limiting chord triple in the regular heptagon is exactly the
nominal triple. Rotate the full chord to the horizontal diameter first. -/
namespace Pessimal.Near
noncomputable section
open Heptagon Real Set
open scoped ComplexConjugate

private theorem unrotate_seg (i : Fin 7) {t : ℝ} {x : ℂ}
    (h : Seg (convexHull ℝ (range m)) (t • trial m i (1/2)) x) :
    Seg Seven.H (t • Seven.half) (m (-i)*x) := by
  rw [hull] at h
  refine ⟨rotate_mem (-i) h.1,?_⟩
  have h' := rotate_mem (-i) h.2
  rwa [mul_add,trial_rotate,mul_smul_comm,m_cancel] at h'

private theorem unrotate_bound (i : Fin 7) {p r : ℂ}
    (h : twice m ≤ 4*density*det (trial m i (1/2)) (p-r)) :
    critical ≤ det Seven.half (m (-i)*p-m (-i)*r) := by
  rw [← mul_sub]
  have he := det_rotate (-i) (trial m i (1/2)) (p-r)
  rw [trial_rotate,m_cancel] at he
  rw [trial_rotate] at h
  rw [he]
  rw [twice_m,← density_eq] at h
  have hA := critical_pos
  have hB := polygon_area_pos
  field_simp at h
  apply le_of_mul_le_mul_left _ hB
  linarith only [h]

theorem rigid (i : Fin 7) : Rigid m density b i := by
  intro l k p r h
  obtain ⟨hl,hk⟩ := Seven.horizontal_full h.length (unrotate_seg i h.whole)
  subst l
  have hp := unrotate_seg i h.top
  have hr := unrotate_seg i h.bottom
  have hb := h.bound
  rw [one_smul] at hp hr hb
  obtain ⟨hpt,hrt⟩ := Seven.horizontal_pair hp hr (unrotate_bound i hb)
  refine ⟨rfl,?_,?_,?_⟩
  · rw [rotate_ray,opposite_midpoint,← hk,m_cancel']
  · rw [rotate_ray,ray_upper_left,← hpt,m_cancel']
  · rw [rotate_ray,ray_lower_left,← hrt,m_cancel']

end
end Pessimal.Near

