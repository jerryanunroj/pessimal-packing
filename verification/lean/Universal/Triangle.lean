module

public import Universal.FrameArea
import Mathlib.Tactic.Module

@[expose] public section

/- Areas of open triangles from a diagonal dissection of the unit square. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory

def tri (a b c : ℂ) : Set ℂ :=
  {p | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = a + x • (b-a) + y • (c-a)}

theorem tri_subset {K : Set ℂ} {a b c : ℂ} (hK : Convex ℝ K)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : tri a b c ⊆ K := by
  rintro _ ⟨x,y,hx,hy,hxy,rfl⟩
  have hu : 0 < x+y := add_pos hx hy
  have hf : x/(x+y) + y/(x+y) = 1 := by rw [← add_div, div_self hu.ne']
  have hp := hK hb hc (div_nonneg hx.le hu.le) (div_nonneg hy.le hu.le) hf
  convert hK.add_smul_sub_mem ha hp ⟨hu.le,hxy.le⟩ using 1
  rw [smul_sub (x+y), smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hu.ne']
  module

namespace Triangle

def standard : Set ℂ := {p | 0 < p.re ∧ 0 < p.im ∧ p.re + p.im < 1}

theorem standard_open : IsOpen standard :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

theorem image (a b c : ℂ) :
    tri a b c = (fun p => a+p) '' (columns (b-a) (c-a) '' standard) := by
  ext p
  constructor
  · rintro ⟨x,y,hx,hy,h,rfl⟩
    exact ⟨_,⟨⟨x,y⟩,⟨hx,hy,h⟩,rfl⟩,(add_assoc _ _ _).symm⟩
  · rintro ⟨_,⟨q,⟨hx,hy,h⟩,rfl⟩,rfl⟩
    exact ⟨q.re,q.im,hx,hy,h,(add_assoc _ _ _).symm⟩

private def square : Set ℂ := {p | p.re ∈ Ioo 0 1 ∧ p.im ∈ Ioo 0 1}

private theorem square_volume : volume square = 1 := by
  have mt : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  change volume (Complex.measurableEquivRealProd ⁻¹' (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)) = 1
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage mt.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  simp

private def lower : Set ℂ := {p | 0 < p.im ∧ p.im < p.re ∧ p.re < 1}
private def upper : Set ℂ := {p | 0 < p.re ∧ p.re < p.im ∧ p.im < 1}

private theorem lower_eq : lower = columns 1 (1+Complex.I) '' standard := by
  ext p
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨p.re-p.im,p.im⟩,⟨sub_pos.mpr h2,h1,?_⟩,?_⟩
    · simpa using h3
    · apply Complex.ext <;> simp
  · rintro ⟨q,⟨h1,h2,h3⟩,rfl⟩
    simp [lower]
    exact ⟨h2,by linarith,h3⟩

private theorem upper_eq : upper = columns Complex.I (1+Complex.I) '' standard := by
  ext p
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨p.im-p.re,p.re⟩,⟨sub_pos.mpr h2,h1,?_⟩,?_⟩
    · simpa using h3
    · apply Complex.ext <;> simp
  · rintro ⟨q,⟨h1,h2,h3⟩,rfl⟩
    simp [upper]
    exact ⟨h2,by linarith,h3⟩

private theorem diagonal_null : ∀ᵐ p : ℂ ∂volume, p.re ≠ p.im := by
  apply ae_iff.mpr
  have h : volume (columns (1+Complex.I) 0 '' univ) = 0 := by
    rw [Measure.addHaar_image_linearMap,columns_det]
    simp [det]
  apply measure_mono_null _ h
  intro p hp
  have he : p.re = p.im := not_not.mp hp
  refine ⟨p,mem_univ _,?_⟩
  apply Complex.ext <;> simp [he]


theorem standard_area : 2 * area standard = 1 := by
  have hl : lower ⊆ square := by
    rintro p ⟨h1,h2,h3⟩
    exact ⟨⟨h1.trans h2,h3⟩,⟨h1,h2.trans h3⟩⟩
  have hu : upper ⊆ square := by
    rintro p ⟨h1,h2,h3⟩
    exact ⟨⟨h1,h2.trans h3⟩,⟨h1.trans h2,h3⟩⟩
  have he : lower ∪ upper =ᵐ[volume] square := by
    filter_upwards [diagonal_null] with p hp
    constructor
    · exact fun h => union_subset hl hu h
    · rintro ⟨hx,hy⟩
      rcases lt_or_gt_of_ne hp with h | h
      · exact Or.inr ⟨hx.1,h,hy.2⟩
      · exact Or.inl ⟨hy.1,h,hx.2⟩
  have hm : MeasurableSet upper := by
    have ho : IsOpen upper :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    exact ho.measurableSet
  have hd : Disjoint lower upper :=
    disjoint_left.mpr fun _ a b => (not_lt_of_ge a.2.1.le) b.2.1
  have hf : volume square ≠ ⊤ := by rw [square_volume]; simp
  have hi : area (lower ∪ upper) = 1 := by
    unfold area
    rw [measureReal_congr he,Measure.real,square_volume,ENNReal.toReal_one]
  have ht : area (lower ∪ upper) = area lower + area upper :=
    measureReal_union hd hm (measure_ne_top_of_subset hl hf) (measure_ne_top_of_subset hu hf)
  rw [ht,lower_eq,upper_eq,area_linearMap_image,area_linearMap_image] at hi
  simpa [det,two_mul] using hi

end Triangle

theorem tri_open {a b c : ℂ} (h : det (b-a) (c-a) ≠ 0) : IsOpen (tri a b c) := by
  rw [Triangle.image]
  apply isOpenMap_add_left
  exact (frame (b-a) (c-a) h).isOpenMap Triangle.standard Triangle.standard_open

theorem tri_measurable {a b c : ℂ} (h : det (b-a) (c-a) ≠ 0) :
    MeasurableSet (tri a b c) :=
  (tri_open h).measurableSet

/-- Measurability is also valid for collinear data. -/
theorem tri_measurable_all (a b c : ℂ) : MeasurableSet (tri a b c) := by
  have hσ : IsSigmaCompact Triangle.standard := by
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    have : LocallyCompactSpace Triangle.standard := Triangle.standard_open.locallyCompactSpace
    infer_instance
  have hi : IsSigmaCompact (tri a b c) := by
    rw [Triangle.image]
    exact (hσ.image (columns _ _).continuous_of_finiteDimensional).image (by fun_prop)
  obtain ⟨s,hs,he⟩ := hi
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hs n).measurableSet

theorem tri_finite (a b c : ℂ) : volume (tri a b c) ≠ ⊤ := by
  have hf : ({a,b,c} : Set ℂ).Finite := by simp
  have hs := subset_convexHull ℝ ({a,b,c} : Set ℂ)
  exact measure_ne_top_of_subset (tri_subset (convex_convexHull ℝ _)
    (hs (by simp)) (hs (by simp)) (hs (by simp))) (hf.isCompact_convexHull ℝ).measure_ne_top

theorem tri_area (a b c : ℂ) :
    2*area (tri a b c) = |det (b-a) (c-a)| := by
  rw [Triangle.image,area_shift_image,area_linearMap_image,mul_left_comm,
    Triangle.standard_area,mul_one]
  simp

end
end Pessimal
