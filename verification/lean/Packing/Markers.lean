module

public import Packing.Bounds
public import Universal.Triangle

@[expose] public section

/- Geometric meanings of the extremal determinant. The maximizing
parallelogram has area F. The two marked triangles have mean area F. -/
namespace Pessimal.HalfFrame
noncomputable section
open Set

variable {K : Set ℂ} {z r p q o : ℂ}

theorem parallelogram (h : HalfFrame K z r p q) :
    translate q (cell z (p-q)) ⊆ K ∧ area (translate q (cell z (p-q))) = F K z := by
  constructor
  · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    have h1 : q + x • z ∈ K := by
      simpa using h.body.convex.add_smul_sub_mem h.low.1 h.low.2 (show x ∈ Icc 0 1 from ⟨hx.1,hx.2.le⟩)
    have h2 : p + x • z ∈ K := by
      simpa using h.body.convex.add_smul_sub_mem h.high.1 h.high.2 (show x ∈ Icc 0 1 from ⟨hx.1,hx.2.le⟩)
    have hm := h.body.convex.add_smul_sub_mem h1 h2 (show y ∈ Icc 0 1 from ⟨hy.1,hy.2.le⟩)
    rwa [add_sub_add_right_eq_sub,add_assoc] at hm
  · rw [area_translate,cell_area,h.maximal,abs_of_pos h.positive]

theorem triangle_areas (h : HalfFrame K z r p q) (o : ℂ)
    (hp : 0 ≤ det z (p-o)) (hq : 0 ≤ det z (o-q)) :
    area (tri o (o+2*z) (2*(p+z)-o)) = 2*det z (p-o) ∧
    area (tri o (2*(q+z)-o) (o+2*z)) = 2*det z (o-q) ∧
    (area (tri o (o+2*z) (2*(p+z)-o)) + area (tri o (2*(q+z)-o) (o+2*z)))/2 = F K z := by
  have ha := tri_area o (o+2*z) (2*(p+z)-o)
  have hb := tri_area o (2*(q+z)-o) (o+2*z)
  rw [show det (o+2*z-o) (2*(p+z)-o-o) = 4*det z (p-o) by simp [det]; ring,
    abs_of_nonneg (mul_nonneg (by norm_num) hp)] at ha
  rw [show det (2*(q+z)-o-o) (o+2*z-o) = 4*det z (o-q) by simp [det]; ring,
    abs_of_nonneg (mul_nonneg (by norm_num) hq)] at hb
  have he : F K z = det z (p-o) + det z (o-q) := by rw [← h.maximal]; simp [det]; ring
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [ha,hb,he]⟩

/-- Interpolation along the segment between left endpoints realizes the
entire linear tradeoff between the two areas, including equality at 1/2. -/
theorem triangle_split (h : HalfFrame K z r p q) (s : ℝ) (hs : s ∈ Icc 0 1) :
    ∃ o ∈ K, area (tri o (o+2*z) (2*(p+z)-o)) = 2*(1-s)*F K z ∧
      area (tri o (2*(q+z)-o) (o+2*z)) = 2*s*F K z := by
  let o := (1-s) • q + s • p
  have hp : det z (p-o) = (1-s)*F K z := by
    rw [← h.maximal]
    simp [o,det]
    ring
  have hq : det z (o-q) = s*F K z := by
    rw [← h.maximal]
    simp [o,det]
    ring
  obtain ⟨ha,hb,_⟩ := h.triangle_areas o
    (hp.symm ▸ mul_nonneg (sub_nonneg.mpr hs.2) h.positive.le)
    (hq.symm ▸ mul_nonneg hs.1 h.positive.le)
  refine ⟨o,h.body.convex h.low.1 h.high.1 (sub_nonneg.mpr hs.2) hs.1 (by ring),?_,?_⟩
  · rw [ha,hp,mul_assoc]
  · rw [hb,hq,mul_assoc]

theorem marked_copies (h : HalfFrame K z r p q) (ho : o ∈ K) :
    let C := doubleCopy K (2*z) (2*(p-q)) (2*q)
    DoubleLattice K (range C) ∧ o ∈ C (false,0) ∧ o+2*z ∈ C (false,1,0) ∧
      2*(p+z)-o ∈ C (true,1,1) ∧ 2*(q+z)-o ∈ C (true,1,0) := by
  refine ⟨⟨_,_,_,h.independent,h.clear,rfl⟩,?_,?_,?_,?_⟩
  · simpa [doubleCopy] using ho
  · exact ⟨o,ho,by simp [periodVec,add_comm]⟩
  · exact ⟨2*q-o,⟨o,ho,rfl⟩,by simp [periodVec]; ring⟩
  · exact ⟨2*q-o,⟨o,ho,rfl⟩,by simp [periodVec]; ring⟩

end
end Pessimal.HalfFrame
