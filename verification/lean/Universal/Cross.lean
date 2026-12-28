module

public import Universal.Triangle

@[expose] public section

/- The determinant of two chord vectors is bounded by twice the area. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory

variable {K : Set ℂ} {a b c d z w : ℂ}

theorem tri_det {x : ℂ} (hx : x ∈ tri a b c) :
    ∃ t : ℝ, 0 < t ∧ det (b-a) (x-a) = t * det (b-a) (c-a) := by
  obtain ⟨s,t,_,ht,_,rfl⟩ := hx
  refine ⟨t,ht,?_⟩
  simp only [det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem Body.tri_area_le (hK : Body K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    |det (b-a) (c-a)| ≤ 2 * area K := by
  rw [← tri_area]
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (tri_subset hK.convex ha hb hc) hK.compact.measure_ne_top) (by norm_num)

theorem Body.chord_det_le (hK : Body K)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    det (b-a) (d-c) ≤ 2 * area K := by
  have he : det (b-a) (d-c) = det (b-a) (d-a) - det (b-a) (c-a) := by
    simp only [det,Complex.sub_re,Complex.sub_im]
    ring
  rw [he]
  rcases le_or_gt 0 (det (b-a) (c-a)) with h₁ | h₁
  · exact (sub_le_self _ h₁).trans ((le_abs_self _).trans (hK.tri_area_le ha hb hd))
  rcases le_or_gt (det (b-a) (d-a)) 0 with h₂ | h₂
  · linarith [(neg_le_abs _).trans (hK.tri_area_le ha hb hc)]
  have hdis : Disjoint (tri a b c) (tri a b d) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,hs,hs'⟩ := tri_det hx
    obtain ⟨t,ht,ht'⟩ := tri_det hy
    have hl : det (b-a) (x-a) < 0 := hs'.trans_lt (mul_neg_of_pos_of_neg hs h₁)
    have hr : 0 < det (b-a) (x-a) := lt_of_lt_of_eq (mul_pos ht h₂) ht'.symm
    exact (not_lt_of_ge hl.le) hr
  have hsub := tri_subset hK.convex ha hb hc
  have hsub' := tri_subset hK.convex ha hb hd
  have hsum : area (tri a b c) + area (tri a b d) ≤ area K := by
    unfold area
    rw [← measureReal_union hdis (tri_measurable h₂.ne')
      (measure_ne_top_of_subset hsub hK.compact.measure_ne_top)
      (measure_ne_top_of_subset hsub' hK.compact.measure_ne_top)]
    exact measureReal_mono (union_subset hsub hsub') hK.compact.measure_ne_top
  have h3 := tri_area a b c
  have h4 := tri_area a b d
  rw [abs_of_neg h₁] at h3
  rw [abs_of_pos h₂] at h4
  linarith

theorem Body.sym_det_le (hK : Body K) (hz : z ∈ sym K) (hw : w ∈ sym K) :
    2 * det z w ≤ area K := by
  obtain ⟨b,hb,a,ha,he⟩ := hz
  obtain ⟨d,hd,c,hc,hf⟩ := hw
  have h := hK.chord_det_le ha hb hc hd
  have hm : det (2*z) (2*w) = 4 * det z w := by
    simp [det]
    ring
  rw [he,hf,hm] at h
  linarith

end
end Pessimal
