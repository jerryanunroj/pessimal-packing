module

public import Universal.Layout
public import Universal.Nonsmooth

@[expose] public section

/- The rectangle proposition in ordinary affine coordinates, including
the exact factor for the half-length parallelogram minimum. -/
namespace Pessimal
noncomputable section
open Set Complex

variable {K : Set ℂ} {z w : ℂ}

theorem det_linear_image (e : ℂ ≃L[ℝ] ℂ) (p q : ℂ) :
    det (e p) (e q) = det (e 1) (e I) * det p q := by
  have hf (x : ℂ) : e x = x.re • e 1 + x.im • e I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hf p,hf q]
  simp only [det, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

theorem Body.delta_linear_image (hK : Body K) (e : ℂ ≃L[ℝ] ℂ) :
    delta (e '' K) = |det (e 1) (e I)| * delta K := by
  have hL := hK.frame_image e
  refine le_antisymm ?_ (hL.chordBound_iff.mp
    (hK.chordBound.linear_image e (det_linear_image e)))
  have hb := hL.chordBound.linear_image e.symm (det_linear_image e.symm)
  rw [image_image] at hb
  have hb' : ChordBound K (|det (e.symm 1) (e.symm I)| * delta (e '' K)) := by
    simpa using hb
  have he : det (e 1) (e I) * det (e.symm 1) (e.symm I) = 1 := by
    rw [← det_linear_image]
    simp [det]
  have hh := mul_le_mul_of_nonneg_left (hK.chordBound_iff.mp hb') (abs_nonneg (det (e 1) (e I)))
  rwa [← mul_assoc, ← abs_mul, he, abs_one, one_mul] at hh

theorem Body.delta_translate (hK : Body K) (t : ℂ) :
    delta ((fun p => t+p) '' K) = delta K := by
  have hL := hK.shift_image t
  refine le_antisymm ?_ (hL.chordBound_iff.mp (hK.chordBound.translate t))
  have hb := hL.chordBound.translate (-t)
  rw [image_image] at hb
  exact hK.chordBound_iff.mp (by simpa using hb)

theorem Body.delta_frame_symm (hK : Body K) (hn : det z w ≠ 0) :
    delta ((frame z w hn).symm '' K) = delta K / |det z w| := by
  rw [hK.delta_linear_image,det_frame_symm,abs_div]
  simp [det,div_eq_inv_mul]

/-- Every plane convex body admits coordinates with two full chords of
length at least two along the axes and the corners of a 1 by Δ and a
Δ by 1 rectangle on the boundary. -/
theorem Body.two_inscribed_rectangles (hK : Body K) :
    ∃ (e : ℂ ≃L[ℝ] ℂ) (x y a b : ℝ),
      (1 : ℂ) ∈ sym (e '' K) ∧ I ∈ sym (e '' K) ∧
      Corners (e '' K) x y 1 (delta (e '' K)) ∧
      Corners (e '' K) a b (delta (e '' K)) 1 := by
  obtain ⟨z,hz,w,hw,hm,p,q,hp,hp',hq,hq'⟩ :=
    hK.two_rectangles_general hK.delta_pos hK.chordBound
  obtain ⟨x,y,a,b,ha,hb⟩ := frame_corners hm.ne' hp hp' hq hq'
  refine ⟨(frame z w hm.ne').symm,x,y,a,b,?_,?_,?_⟩
  · rw [sym_frame]
    exact ⟨_,hz,frame_symm_fst hm.ne'⟩
  · rw [sym_frame]
    exact ⟨_,hw,frame_symm_snd hm.ne'⟩
  · rw [hK.delta_frame_symm,abs_of_pos hm]
    exact ⟨ha,hb⟩

end
end Pessimal
