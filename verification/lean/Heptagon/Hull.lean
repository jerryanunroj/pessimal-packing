module

public import Heptagon.Vertices

@[expose] public section

namespace Heptagon
noncomputable section
open Real

variable {w : ℝ} {p : Pt} {i : ℤ} {z : ℂ}

theorem axes_origin (w : ℝ) (p : Pt) (i : ℤ) : axes w p i p.asC = (0,0) := by
  simp [axes,Pt.asC]

theorem side_in_hull (w : ℝ) (p : Pt) (i : ℤ) {y : ℝ} (hy : |y| ≤ v) :
    ∃ z ∈ convexHull ℝ (vertices w p), axes w p i z = (u,y) := by
  have hv := v_pos
  have lo : axes w p i (vertex w p i) = (u,v) := by
    simp [axes_vertex,u,v]
  have hi : axes w p i (vertex w p (i+1)) = (u,-v) := by
    rw [axes_vertex,show t+((i-(i+1):ℤ):ℝ)*(2*t) = -t by push_cast; ring, Real.cos_neg, Real.sin_neg]
    rfl
  let a := (v+y)/(2*v)
  let b := (v-y)/(2*v)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hy).1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [(abs_le.mp hy).2]) (by positivity)
  have h : a+b = 1 := by unfold a b; field_simp; ring
  refine ⟨_,convex_convexHull ℝ (vertices w p)
    (subset_convexHull _ _ (vertex_in w p i)) (subset_convexHull _ _ (vertex_in w p (i+1)))
    ha hb h,?_⟩
  rw [axes_affine _ _ _ h,lo,hi]
  apply Prod.ext
  · change a*u+b*u = u
    rw [← add_mul,h,one_mul]
  · change a*v+b*(-v) = y
    unfold a b
    field_simp
    ring

theorem center_in_hull (w : ℝ) (p : Pt) : p.asC ∈ convexHull ℝ (vertices w p) := by
  obtain ⟨z,hz,eq⟩ := side_in_hull w p 0 (y:=0) (by rw [abs_zero]; exact v_pos.le)
  have h : axes w p 0 (vertex w p 4) = (-1,0) := by
    rw [axes_vertex,show t+((0-4:ℤ):ℝ)*(2*t) = -π by push_cast; linarith [t_seven],
      Real.cos_neg,Real.sin_neg,Real.cos_pi,Real.sin_pi,neg_zero]
  have hu := u_pos
  have hd := d_pos
  have sum : 1/d+u/d = 1 := by field_simp; exact rfl
  have mem := convex_convexHull ℝ (vertices w p) hz
    (subset_convexHull _ _ (vertex_in w p 4))
    (show 0 ≤ 1/d by positivity) (show 0 ≤ u/d by positivity) sum
  have iden : (1/d) • z + (u/d) • vertex w p 4 = p.asC := by
    apply axes_inj w p 0
    rw [axes_affine _ _ _ sum,eq,h,axes_origin]
    apply Prod.ext <;> simp [div_eq_mul_inv,mul_comm]
  exact iden ▸ mem

theorem fan_in_hull (h : axes w p i z ∈ fanClosed) : z ∈ convexHull ℝ (vertices w p) := by
  let x := (axes w p i z).1
  let y := (axes w p i z).2
  have hxy : axes w p i z = (x,y) := rfl
  have hu := u_pos
  have hx : 0 ≤ x ∧ x ≤ u := h.1
  have hy : |y| ≤ x/u*v := h.2
  rcases hx.1.eq_or_lt with e|e
  · have eq : z = p.asC := by
      apply axes_inj w p i
      rw [axes_origin,hxy,← e]
      rw [← e] at hy
      simp at hy
      rw [hy]
    rw [eq]
    exact center_in_hull w p
  let a := x/u
  have ha : 0 < a := div_pos e hu
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hu).mpr hx.2)
  have bound : |y/a| ≤ v := by
    rw [abs_div, abs_of_pos ha,div_le_iff₀ ha,mul_comm v]
    exact hy
  obtain ⟨s,hs,eq⟩ := side_in_hull w p i bound
  have sum : a+(1-a) = 1 := by ring
  have mem := convex_convexHull ℝ (vertices w p) hs (center_in_hull w p) ha.le hb sum
  have iden : a • s + (1-a) • p.asC = z := by
    apply axes_inj w p i
    rw [axes_affine _ _ _ sum,eq,axes_origin,hxy]
    apply Prod.ext
    · change a*u+(1-a)*0 = x
      rw [mul_zero,add_zero]
      exact div_mul_cancel₀ _ hu.ne'
    · change a*(y/a)+(1-a)*0 = y
      rw [mul_zero,add_zero,mul_div_cancel₀ _ ha.ne']
  exact iden ▸ mem

theorem closedCopy_hull (w : ℝ) (p : Pt) :
    closedCopy w p = convexHull ℝ (vertices w p) := by
  apply Set.Subset.antisymm _ (convexHull_min (vertices_subset w p) (closedCopy_convex w p))
  intro z hz
  obtain ⟨i,_,hi⟩ := fans_cover hz
  exact fan_in_hull hi

theorem copy_disk (w : ℝ) (p : Pt) : closedCopy w p ⊆ Metric.closedBall p.asC 1 := by
  rw [closedCopy_hull]
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨i,_,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm,vertex,add_sub_cancel_left,unit_norm]

end
end Heptagon
