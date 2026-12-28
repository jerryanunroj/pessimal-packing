module

public import Comparison.Optimal

@[expose] public section

/- The exact trapezoid area formula for seven ordered rows, including zero
lengths and coinciding levels. No relation between horizontal offsets
is needed. -/
namespace Pessimal.Comparison
noncomputable section
open Set Complex MeasureTheory

variable {K : Set ℂ} {x y k : ℝ} {p q a b c u v : ℂ}

private theorem uphill_tri {z : ℂ} (h1 : a.im < b.im) (h2 : a.im ≤ c.im) (h3 : c.im ≤ b.im)
    (hz : z ∈ tri a b c) : a.im < z.im ∧ z.im < b.im := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  simp only [Complex.add_im,Complex.smul_im,Complex.sub_im,smul_eq_mul]
  constructor
  · linarith only [mul_pos hs (sub_pos.mpr h1),mul_nonneg ht.le (sub_nonneg.mpr h2)]
  · linarith only [mul_pos (sub_pos.mpr hst) (sub_pos.mpr h1),
      mul_nonneg ht.le (sub_nonneg.mpr h3)]

/-- A trapezoid is represented by its two triangular pieces, omitting
the diagonal and sides. A zero height or zero total width gives no area. -/
def band (p q : ℂ) (x y : ℝ) : Set ℂ :=
  if p.im < q.im ∧ 0 < x+y then
    tri p (q+(y:ℂ)) (p+(x:ℂ)) ∪ tri p (q+(y:ℂ)) q
  else ∅

private structure StripArea (S : Set ℂ) (l r A : ℝ) : Prop where
  measurable : MeasurableSet S
  finite : volume S ≠ ⊤
  levels : ∀ z ∈ S, l < z.im ∧ z.im < r
  order : l ≤ r
  value : 2 * area S = A

private theorem StripArea.join {S T : Set ℂ} {l m r A B : ℝ}
    (h : StripArea S l m A) (h' : StripArea T m r B) :
    StripArea (S ∪ T) l r (A+B) := by
  refine ⟨h.measurable.union h'.measurable,measure_union_ne_top h.finite h'.finite,?_,
    h.order.trans h'.order,?_⟩
  · rintro z (hz | hz)
    · exact ⟨(h.levels z hz).1,(h.levels z hz).2.trans_le h'.order⟩
    · exact ⟨h.order.trans_lt (h'.levels z hz).1,(h'.levels z hz).2⟩
  · have hd : Disjoint S T :=
      disjoint_left.mpr fun z hs ht => (h.levels z hs).2.not_ge (h'.levels z ht).1.le
    have he : area (S ∪ T) = area S + area T :=
      measureReal_union hd h'.measurable h.finite h'.finite
    rw [he,mul_add,h.value,h'.value]

private theorem band_data (p q : ℂ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : p.im ≤ q.im) :
    StripArea (band p q x y) p.im q.im ((x+y)*(q.im-p.im)) := by
  unfold band
  split
  swap
  · rename_i hh
    refine ⟨MeasurableSet.empty,by simp,by simp,hg,?_⟩
    rcases hg.eq_or_lt with he | he
    · simp [area,he]
    · have hz := le_antisymm (le_of_not_gt (fun h => hh ⟨he,h⟩)) (add_nonneg hx hy)
      simp [area,hz]
  rename_i hh
  obtain ⟨he,hz⟩ := hh
  let A := tri p (q+(y:ℂ)) (p+(x:ℂ))
  let B := tri p (q+(y:ℂ)) q
  have ha : det (q+(y:ℂ)-p) (p+(x:ℂ)-p) = -x*(q.im-p.im) := by
    simp [det]
    ring
  have hc : det (q+(y:ℂ)-p) (q-p) = y*(q.im-p.im) := by
    simp [det]
    ring
  have hu : 0 < q.im-p.im := sub_pos.mpr he
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hA hB
    obtain ⟨s,hs,h₁⟩ := tri_det hA
    obtain ⟨t,ht,h₂⟩ := tri_det hB
    rw [ha] at h₁
    rw [hc] at h₂
    have hv : 0 < s*x+t*y := by
      rcases hx.eq_or_lt with hx | hx
      · have hy' : 0 < y := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hx.le) (mul_pos ht hy')
      · exact add_pos_of_pos_of_nonneg (mul_pos hs hx) (mul_nonneg ht.le hy)
    linarith only [mul_pos hv hu,h₁,h₂]
  have hmA : MeasurableSet A := tri_measurable_all _ _ _
  have hmB : MeasurableSet B := tri_measurable_all _ _ _
  have hm : area (A ∪ B) = area A + area B :=
    measureReal_union hd hmB (tri_finite _ _ _) (tri_finite _ _ _)
  refine ⟨hmA.union hmB,measure_union_ne_top (tri_finite _ _ _) (tri_finite _ _ _),
    ?_,hg,?_⟩
  · rintro z (hz' | hz')
    · have ht := uphill_tri (a:=p) (b:=q+(y:ℂ)) (c:=p+(x:ℂ)) (by simpa)
        (by simp) (by simpa using hg) hz'
      simpa using ht
    · have ht := uphill_tri (a:=p) (b:=q+(y:ℂ)) (c:=q) (by simpa)
        hg (by simp) hz'
      simpa using ht
  have hA : 2 * area A = x*(q.im-p.im) := by
    unfold A
    rw [tri_area,ha,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hx hu.le)]
  have hB : 2 * area B = y*(q.im-p.im) := by
    unfold B
    rw [tri_area,hc,abs_of_nonneg (mul_nonneg hy hu.le)]
  change 2 * area (A ∪ B) = _
  linarith only [hm,hA,hB]

theorem band_subset (h : Body K) (h1 : Row K p x) (h2 : Row K q y) :
    band p q x y ⊆ K := by
  unfold band
  split
  · exact union_subset (tri_subset h.convex h1.1 h2.2 h1.2)
      (tri_subset h.convex h1.1 h2.2 h2.1)
  · exact empty_subset _

/-- A base and two points at the same positive height force a trapezoid
of area equal to height times mean width. Coordinates place the base
on the lower horizontal line. This is the cap estimate of Section 11. -/
theorem cap_trapezoid (h : Body K) (hp : Row K p x) (hq : Row K q y)
    {height ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ε ≤ height)
    (hg : q.im - p.im = height - ε) :
    band p q x y ⊆ K ∩ {z : ℂ | p.im < z.im} ∧
    area (band p q x y) = (x+y)*(height-ε)/2 ∧
    (x+y)*(height-ε)/2 ≤ area (K ∩ {z : ℂ | p.im < z.im}) := by
  have data := band_data p q hx hy (by linarith)
  have sub : band p q x y ⊆ K ∩ {z : ℂ | p.im < z.im} :=
    subset_inter (band_subset h hp hq) (fun _ hz => (data.levels _ hz).1)
  have eq : area (band p q x y) = (x+y)*(height-ε)/2 := by
    rw [← hg,← data.value]
    ring
  refine ⟨sub,eq,?_⟩
  rw [← eq]
  exact measureReal_mono sub (measure_ne_top_of_subset inter_subset_left h.compact.measure_ne_top)

/-- The twelve-point polygon decomposed into six trapezoids.
The omitted edges and diagonals are not counted in the area. -/
def polygon (a u p c q v b : ℂ) (k x : ℝ) : Set ℂ :=
  band a u 0 1 ∪ band u p 1 k ∪ band p c k x ∪ band c q x k ∪ band q v k 1 ∪ band v b 1 0

theorem polygon_area (hk : 0 ≤ k) (hx : 0 ≤ x) (h1 : a.im ≤ u.im) (h2 : u.im ≤ p.im)
    (h3 : p.im ≤ c.im) (h4 : c.im ≤ q.im) (h5 : q.im ≤ v.im) (h6 : v.im ≤ b.im)
    (hg : q.im-p.im = 1) :
    2 * area (polygon a u p c q v b k x) = (b.im-a.im) + x - 1 + (v.im-u.im)*k := by
  have r1 := band_data a u le_rfl zero_le_one h1
  have r2 := r1.join (band_data u p zero_le_one hk h2)
  have r3 := r2.join (band_data p c hk hx h3)
  have r4 := r3.join (band_data c q hx hk h4)
  have r5 := r4.join (band_data q v hk zero_le_one h5)
  have r6 := r5.join (band_data v b zero_le_one le_rfl h6)
  rw [polygon,r6.value]
  linarith only [congrArg (fun t => (x-1)*t) hg]

/-- Seven rows of lengths zero, one, k, W, k, one, zero. The two
rows of length k are one unit apart. -/
theorem trapezoids (h : Body K) (ha : a ∈ K) (hu : Row K u 1) (hp : Row K p k)
    (hc : Row K c x) (hq : Row K q k) (hv : Row K v 1) (hb : b ∈ K)
    (hk : 0 ≤ k) (hx : 0 ≤ x) (h1 : a.im ≤ u.im) (h2 : u.im ≤ p.im)
    (h3 : p.im ≤ c.im) (h4 : c.im ≤ q.im) (h5 : q.im ≤ v.im) (h6 : v.im ≤ b.im)
    (hg : q.im-p.im = 1) :
    (b.im-a.im) + x - 1 + (v.im-u.im)*k ≤ 2 * area K := by
  rw [← polygon_area hk hx h1 h2 h3 h4 h5 h6 hg]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply measureReal_mono _ h.compact.measure_ne_top
  exact union_subset (union_subset (union_subset (union_subset (union_subset
    (band_subset h (Row.point ha) hu) (band_subset h hu hp))
    (band_subset h hp hc)) (band_subset h hc hq)) (band_subset h hq hv))
    (band_subset h hv (Row.point hb))

theorem Pair.area (h : Pair K p q k) (hK : Square K) (hu : Units K u v) :
    3 + (v.im-u.im)*k ≤ 2 * area K := by
  obtain ⟨b,hb,a,ha,he⟩ := hK.tall
  obtain ⟨c,hc,h3,h4⟩ := h.wide_between hK
  obtain ⟨h2,h5⟩ := h.nestled hu
  have h1 : a.im ≤ u.im := by linarith only [he,(hK.span hb hu.lower.1).2]
  have h6 : v.im ≤ b.im := by linarith only [he,(hK.span hu.upper.1 ha).2]
  have ht := trapezoids h.body ha hu.lower h.lower hc h.upper hu.upper hb h.pos.le
    (by norm_num) h1 h2 h3 h4 h5 h6 h.gap
  rw [he] at ht
  linarith

end
end Pessimal.Comparison
