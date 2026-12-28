module

public import Universal.Sectors

@[expose] public section

/- A radial triangulation of the convex hull. Except on finitely many
lines, the minimizing normalized side distance selects an open triangle. -/
namespace Pessimal.Cap
noncomputable section
open Set Filter MeasureTheory

variable {o a b c d x : ℂ}

theorem side_convex (a b : ℂ) : Convex ℝ {x | 0 ≤ side a b x} := by
  intro p hp q hq u v hu hv he
  change 0 ≤ side a b _
  rw [side_mix _ _ _ _ he]
  exact add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hq)

theorem side_ae_ne (h : side a b o ≠ 0) :
    ∀ᵐ x : ℂ ∂volume, side a b x ≠ 0 := by
  have hm : volume ((fun t => a+t) '' (columns (b-a) 0 '' univ)) = 0 := by
    rw [image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,columns_det]
    simp [det]
  apply ae_iff.mpr
  apply measure_mono_null _ hm
  intro x hx
  have he : det (b-a) (x-a) = 0 := not_not.mp hx
  have hn : det (b-a) (o-a) ≠ 0 := h
  have hf := frame_decompose hn a x
  rw [he,zero_div,zero_smul,add_zero] at hf
  refine ⟨_,⟨⟨det (x-a) (o-a)/det (b-a) (o-a),0⟩,mem_univ _,rfl⟩,?_⟩
  simpa using hf

theorem side_cycle (a b o : ℂ) : side o a b = side a b o := by
  simp only [side,det,Complex.sub_re,Complex.sub_im]
  ring

theorem ordinary (h : 0 < side a b o) :
    ∀ᵐ x : ℂ ∂volume, side a b x ≠ 0 ∧ side o a x ≠ 0 ∧ side o b x ≠ 0 := by
  have h₁ : side o a b ≠ 0 := by rw [side_cycle]; exact h.ne'
  have h₂ : side o b a ≠ 0 := by
    rw [side_neg]
    exact neg_ne_zero.mpr h₁
  exact (side_ae_ne h.ne').and ((side_ae_ne h₁).and (side_ae_ne h₂))

theorem triangle_selection
    (h₀ : 0 < side a b o) (h₁ : 0 < side c a o) (h₂ : 0 < side b d o)
    (hc : 0 < side c a b) (hd : 0 < side b d a)
    (hx : 0 < side a b x) (hne₁ : side o a x ≠ 0) (hne₂ : side o b x ≠ 0)
    (hl : side a b x / side a b o ≤ side c a x / side c a o)
    (hr : side a b x / side a b o ≤ side b d x / side b d o) :
    x ∈ tri o a b := by
  have hpos : 0 < det (a-o) (b-o) := by
    change 0 < side o a b
    rwa [side_cycle]
  let u := det (x-o) (b-o) / det (a-o) (b-o)
  let v := det (a-o) (x-o) / det (a-o) (b-o)
  have he : o + u • (a-o) + v • (b-o) = x := frame_decompose hpos.ne' o x
  have hlaw (p q : ℂ) :
      side p q x = (1-u-v) * side p q o + u * side p q a + v * side p q b := by
    calc
      _ = side p q (o + u • (a-o) + v • (b-o)) := by rw [he]
      _ = _ := by
        simp only [side,det,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
          Complex.smul_re,Complex.smul_im,smul_eq_mul]
        ring
  have hfix : side a b x = (1-u-v) * side a b o := by simpa using hlaw a b
  have hratio : side a b x / side a b o = 1-u-v := by
    rw [hfix,mul_div_cancel_right₀ _ h₀.ne']
  have hsmall : u+v < 1 := by
    have hh := hratio.symm.trans_gt (div_pos hx h₀)
    linarith
  rw [hratio,le_div_iff₀ h₁] at hl
  rw [hratio,le_div_iff₀ h₂] at hr
  have hu : 0 ≤ u := by
    have hh := hlaw b d
    rw [side_start,mul_zero,add_zero] at hh
    exact nonneg_of_mul_nonneg_left (by linarith only [hr,hh] : 0 ≤ u * side b d a) hd
  have hv : 0 ≤ v := by
    have hh := hlaw c a
    rw [side_end,mul_zero,add_zero] at hh
    exact nonneg_of_mul_nonneg_left (by linarith only [hl,hh] : 0 ≤ v * side c a b) hc
  have hu' : u ≠ 0 := by
    rw [side_neg] at hne₂
    exact div_ne_zero (neg_ne_zero.mp hne₂) hpos.ne'
  have hv' : v ≠ 0 := div_ne_zero hne₁ hpos.ne'
  exact ⟨u,v,lt_of_le_of_ne hu hu'.symm,lt_of_le_of_ne hv hv'.symm,hsmall,he.symm⟩

end
end Pessimal.Cap
