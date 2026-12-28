module

public import Universal.Separation
public import Universal.Triangle

@[expose] public section

/- Each polygon edge contributes two open triangles. For the inner
triangle use the coefficient of its central vertex. For the cap triangle
use zero. A point in two sectors would force each coefficient to be
strictly larger than the other. -/
namespace Pessimal.Cap
noncomputable section
open Set MeasureTheory

variable {K : Set ℂ} {o a b c d x y z : ℂ}

theorem side_triangle (hx : x ∈ tri o a b) :
    ∃ s t u : ℝ, 0 < s ∧ 0 < t ∧ 0 < u ∧
      ∀ c d, side c d x = s * side c d o + (t * side c d a + u * side c d b) := by
  obtain ⟨t,u,ht,hu,h,rfl⟩ := hx
  refine ⟨1-(t+u),t,u,sub_pos.mpr h,ht,hu,?_⟩
  intro c d
  simp only [side,det,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem triangle_ratio (hx : x ∈ tri o a b) :
    ∃ s : ℝ, 0 < s ∧ side a b x = s * side a b o ∧
      ∀ c d, Inner c d a b → s * side c d o < side c d x := by
  obtain ⟨s,t,u,hs,ht,hu,he⟩ := side_triangle hx
  refine ⟨s,hs,by simpa using he a b,?_⟩
  intro c d hcd
  rw [he]
  exact lt_add_of_pos_right _ (hcd.weighted ht hu)

def sector (o a b z : ℂ) : Set ℂ := tri o a b ∪ tri z a b

theorem sector_measurable (o a b z : ℂ) : MeasurableSet (sector o a b z) :=
  (tri_measurable_all _ _ _).union (tri_measurable_all _ _ _)

theorem sector_subset (hk : Convex ℝ K)
    (ho : o ∈ K) (ha : a ∈ K) (hb : b ∈ K) (hz : z ∈ K) :
    sector o a b z ⊆ K :=
  union_subset (tri_subset hk ho ha hb) (tri_subset hk hz ha hb)

theorem sector_ratio (hz : side a b z ≤ 0) (hx : x ∈ sector o a b z) :
    ∃ s : ℝ, side a b x ≤ s * side a b o ∧
      ∀ c d, Inner c d a b → 0 ≤ side c d z → s * side c d o < side c d x := by
  rcases hx with hx | hx
  · obtain ⟨s,_,he,hall⟩ := triangle_ratio hx
    exact ⟨s,he.le,fun c d hcd _ => hall c d hcd⟩
  · obtain ⟨s,hs,he,hall⟩ := triangle_ratio hx
    refine ⟨0,?_,?_⟩
    · rw [zero_mul,he]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le hz
    · intro c d hcd h
      rw [zero_mul]
      exact lt_of_le_of_lt (mul_nonneg hs.le h) (hall c d hcd)

theorem sector_disjoint
    (h₁ : Inner a b c d) (h₂ : Inner c d a b)
    (ho₁ : 0 < side a b o) (ho₂ : 0 < side c d o)
    (hy : side a b y ≤ 0) (hy' : 0 ≤ side c d y)
    (hz : side c d z ≤ 0) (hz' : 0 ≤ side a b z) :
    Disjoint (sector o a b y) (sector o c d z) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨s,hs,h⟩ := sector_ratio hy hx
  obtain ⟨t,ht,h'⟩ := sector_ratio hz hx'
  have hst := (mul_lt_mul_iff_left₀ ho₂).mp ((h c d h₂ hy').trans_le ht)
  have hts := (mul_lt_mul_iff_left₀ ho₁).mp ((h' a b h₁ hz').trans_le hs)
  exact (not_lt_of_ge hst.le) hts

theorem sector_area (ho : 0 < side a b o) (hz : side a b z ≤ 0) :
    2 * area (sector o a b z) = -side a b z + side a b o := by
  have hdis : Disjoint (tri o a b) (tri z a b) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨s,hs,he,_⟩ := triangle_ratio hx
    obtain ⟨t,ht,he',_⟩ := triangle_ratio hx'
    have hp := lt_of_lt_of_eq (mul_pos hs ho) he.symm
    exact (not_lt_of_ge (he'.trans_le (mul_nonpos_of_nonneg_of_nonpos ht.le hz))) hp
  have hm : area (sector o a b z) = area (tri o a b) + area (tri z a b) :=
    measureReal_union hdis (tri_measurable_all _ _ _) (tri_finite _ _ _) (tri_finite _ _ _)
  have hf (u : ℂ) : det (a-u) (b-u) = side a b u := by
    simp only [side,det,Complex.sub_re,Complex.sub_im]
    ring
  rw [hm,mul_add,tri_area,tri_area,hf,hf,abs_of_pos ho,abs_of_nonpos hz,add_comm]

end
end Pessimal.Cap
