module

public import Near.Reach

@[expose] public section

/- A point sampled on a ray controls the supporting deficit everywhere
on the body. Subadditivity of the gauge gives the needed estimate
without selecting a supporting line at a nonsmooth contact. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {M : Shape} {a b t : ℝ} {g : Heights} {x : ℂ}

private theorem gauge_combo (hK : Body K) (h0 : (0:ℂ) ∈ interior K)
    {x y z : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    gauge K (u • x + v • y + w • z) ≤ u+v+w := by
  have ha := gauge_add_le hK.convex (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
  refine (ha _ _).trans (add_le_add ((ha _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [gauge_smul_of_nonneg hu,smul_eq_mul]
    exact mul_le_of_le_one_right hu (gauge_le_one_of_mem hx)
  · rw [gauge_smul_of_nonneg hv,smul_eq_mul]
    exact mul_le_of_le_one_right hv (gauge_le_one_of_mem hy)
  · rw [gauge_smul_of_nonneg hw,smul_eq_mul]
    exact mul_le_of_le_one_right hw (gauge_le_one_of_mem hz)

private theorem ray_combo (M : Shape) (i : Fin 7) (x : ℂ) (t w : ℝ) :
    base M i • x + (w*(1-t)-det x (M (i+1))) • M i +
      (w*t-det (M i) x) • M (i+1) = w • ray M i t := by
  apply Complex.ext <;> simp only [ray,mix,base,det,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

private theorem det_side_split (M : Shape) (i : Fin 7) (x : ℂ) :
    det x (side M i) = det x (M (i+1)) + det (M i) x := by
  simp only [side,det,Complex.sub_re,Complex.sub_im]; ring

theorem Traced.center (h : Traced K M a b g) : (0:ℂ) ∈ interior K :=
  h.order.interior_of_points h.body h.points


theorem Traced.roof (h : Traced K M a b g) (i : Fin 7) (j : Fin 5) (hx : x ∈ K) :
    det x (side M i) - base M i ≤ high M g i j * reach M i (knot a b j) x := by
  let t := knot a b j
  let m := reach M i t x
  let w := m * base M i
  have ht : t ∈ Ioo (0:ℝ) 1 := knot_mem h.knots j
  have hd : 0 < base M i := (h.order i).1
  have hw : 0 ≤ w := mul_nonneg (reach_nonneg _ _ _ _) hd.le
  have hr : 0 ≤ w*(1-t)-det x (M (i+1)) := by
    rw [sub_nonneg,show w*(1-t) = m*(base M i*(1-t)) from mul_assoc _ _ _,
      ← div_le_iff₀ (mul_pos hd (sub_pos.mpr ht.2))]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : 0 ≤ w*t-det (M i) x := by
    rw [sub_nonneg,show w*t = m*(base M i*t) from mul_assoc _ _ _,
      ← div_le_iff₀ (mul_pos hd ht.1)]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hc := gauge_combo h.body h.center hx (h.points i) (h.points (i+1)) hd.le hr hl
  rw [ray_combo,gauge_smul_of_nonneg hw,smul_eq_mul] at hc
  have he := (gauge_eq_one_iff_mem_frontier h.body.convex
    (mem_interior_iff_mem_nhds.mp h.center)).mpr (h.hit i j)
  rw [gauge_smul_of_nonneg (add_nonneg zero_le_one (h.nonneg i j)),smul_eq_mul] at he
  have h1 : gauge K (ray M i t) ≤ 1 :=
    gauge_le_one_of_mem (h.body.convex (h.points i) (h.points (i+1))
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _))
  have h2 : 1 - gauge K (ray M i t) ≤ g i j := by
    change (1+g i j) * gauge K (ray M i t) = 1 at he
    linarith only [he,mul_le_of_le_one_right (h.nonneg i j) h1]
  have h3 := mul_le_mul_of_nonneg_left h2 hw
  rw [det_side_split,show high M g i j * reach M i (knot a b j) x = w * g i j by
    change base M i * g i j * m = m * base M i * g i j; ring]
  linarith only [hc,h3]

theorem Traced.eq_hull (h : Traced K M a b g) (hg : g = 0) :
    K = convexHull ℝ (range M) := by
  refine Subset.antisymm ?_ (convexHull_min (range_subset_iff.mpr h.points) h.body.convex)
  intro x hx
  apply h.order.complete
  intro i
  have hs := h.roof i 0 hx
  simpa [high,hg,sub_nonpos] using hs


private theorem lifted_reach {r s t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/100)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs₀ : 1-s ≤ 128/100*(1-t)) (hs₁ : s ≤ 128/100*t)
    (ho : Ordered M) (i : Fin 7) : reach M i t ((1+r) • ray M i s) ≤ 13/10 := by
  have he₁ (x y : ℂ) : det ((1+r) • x) y = (1+r)*det x y := by
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
  have he₂ (x y : ℂ) : det x ((1+r) • y) = (1+r)*det x y := by
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
  have hd : 0 < base M i := (ho i).1
  have hh {u v : ℝ} (hv : 0 < v) (hu : u ≤ 128/100*v) :
      (1+r)*(base M i*u)/(base M i*v) ≤ 13/10 := by
    rw [div_le_iff₀ (mul_pos hd hv),mul_left_comm,mul_left_comm (13/10)]
    apply mul_le_mul_of_nonneg_left _ hd.le
    linarith only [mul_le_mul_of_nonneg_left hu (add_nonneg zero_le_one hr),
      mul_le_mul_of_nonneg_right hr' hv.le,hv]
  rw [reach,he₁,he₂,ray_det_right,ray_det_left]
  exact max_le (by norm_num) (max_le (hh (sub_pos.mpr ht.2) hs₀) (hh ht.1 hs₁))

theorem Traced.high_nonneg (h : Traced K M a b g) (i : Fin 7) (j : Fin 5) :
    0 ≤ high M g i j := mul_nonneg (h.order i).1.le (h.nonneg i j)

private theorem traced_compare (h : Traced K M a b g)
    (hg : ∀ i j, g i j ≤ 1/100) (i : Fin 7) (j k : Fin 5)
    (h₀ : 1-knot a b j ≤ 128/100*(1-knot a b k))
    (h₁ : knot a b j ≤ 128/100*knot a b k) :
    high M g i j ≤ (13/10)*high M g i k := by
  have hp := h.body.compact.isClosed.frontier_subset (h.hit i j)
  have hm := lifted_reach (h.nonneg i j) (hg i j) (knot_mem h.knots k) h₀ h₁ h.order i
  have hl := (h.roof i k hp).trans (mul_le_mul_of_nonneg_left hm (h.high_nonneg i k))
  have he (x y : ℂ) : det ((1+g i j) • x) y = (1+g i j)*det x y := by
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
  rw [he,ray_det_side] at hl
  rw [mul_comm (13/10)]
  apply le_trans _ hl
  unfold high
  exact le_of_eq (by ring)

theorem Traced.outer (h : Traced K M a b g)
    (hg : ∀ i j, g i j ≤ 1/100) (hr : (1-a)/(1-b)<128/100) (i : Fin 7) :
    high M g i 0 ≤ (13/10)*high M g i 1 ∧ high M g i 4 ≤ (13/10)*high M g i 3 := by
  obtain ⟨ha,hb,hb'⟩ := h.knots
  rw [div_lt_iff₀ (by linarith : 0 < 1-b)] at hr
  constructor
  · apply traced_compare h hg
    · exact hr.le
    · change a ≤ 128/100*b; linarith
  · apply traced_compare h hg
    · change 1-(1-a) ≤ 128/100*(1-(1-b)); linarith
    · exact hr.le

end
end Pessimal.Near

