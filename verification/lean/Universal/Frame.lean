module

public import Packing.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

@[expose] public section

/- Coordinate changes for the common determinant and chord conventions. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory

/-- Send the coordinate vectors to the prescribed basis. -/
def frame (z w : ℂ) (h : det z w ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x.re • z + x.im • w
      invFun := fun x => Complex.mk (det x w / det z w) (det z x / det z w)
      map_add' := by
        intro x y
        simp only [Complex.add_re, Complex.add_im, add_smul]
        abel
      map_smul' := by
        intro a x
        simp only [Complex.smul_re, Complex.smul_im, RingHom.id_apply, smul_add, smul_assoc]
      left_inv := by
        intro x
        have hn : z.re * w.im - z.im * w.re ≠ 0 := h
        apply Complex.ext <;>
          simp only [det, Complex.add_re, Complex.add_im, Complex.smul_re,
            Complex.smul_im, smul_eq_mul] <;> rw [div_eq_iff hn] <;> ring
      right_inv := by
        intro x
        have hn : z.re * w.im - z.im * w.re ≠ 0 := h
        apply Complex.ext <;>
          simp only [det, Complex.add_re, Complex.add_im, Complex.smul_re,
            Complex.smul_im, smul_eq_mul] <;>
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hn] <;> ring }

variable {z w : ℂ} {K : Set ℂ} {d : ℝ}

theorem frame_apply (h : det z w ≠ 0) (x : ℂ) :
    frame z w h x = x.re • z + x.im • w := rfl

theorem frame_symm_apply (h : det z w ≠ 0) (x : ℂ) :
    (frame z w h).symm x = Complex.mk (det x w / det z w) (det z x / det z w) := rfl

@[simp] theorem frame_symm_re (h : det z w ≠ 0) (x : ℂ) :
    ((frame z w h).symm x).re = det x w / det z w := rfl

@[simp] theorem frame_symm_im (h : det z w ≠ 0) (x : ℂ) :
    ((frame z w h).symm x).im = det z x / det z w := rfl

@[simp] theorem frame_one (h : det z w ≠ 0) : frame z w h 1 = z := by
  simp [frame_apply]

@[simp] theorem frame_I (h : det z w ≠ 0) : frame z w h Complex.I = w := by
  simp [frame_apply]

@[simp] theorem frame_symm_fst (h : det z w ≠ 0) : (frame z w h).symm z = 1 :=
  (frame z w h).symm_apply_eq.mpr (frame_one h).symm

@[simp] theorem frame_symm_snd (h : det z w ≠ 0) : (frame z w h).symm w = Complex.I :=
  (frame z w h).symm_apply_eq.mpr (frame_I h).symm

theorem det_frame (h : det z w ≠ 0) (x y : ℂ) :
    det (frame z w h x) (frame z w h y) = det z w * det x y := by
  simp only [frame_apply, det, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem det_frame_symm (h : det z w ≠ 0) (x y : ℂ) :
    det ((frame z w h).symm x) ((frame z w h).symm y) = det x y / det z w := by
  apply (eq_div_iff h).mpr
  rw [mul_comm, ← det_frame h, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem Body.frame_image (hK : Body K) (e : ℂ ≃L[ℝ] ℂ) : Body (e '' K) where
  compact := hK.compact.image e.continuous
  convex := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  interior_nonempty := by
    have he : e '' interior K = interior (e '' K) := e.toHomeomorph.image_interior K
    rw [← he]
    exact hK.interior_nonempty.image _

theorem strictConvex_frame_image (hK : StrictConvex ℝ K) (e : ℂ ≃L[ℝ] ℂ) :
    StrictConvex ℝ (e '' K) :=
  hK.linear_image e.toLinearEquiv.toLinearMap e.toHomeomorph.isOpenMap

theorem frontier_frame (e : ℂ ≃L[ℝ] ℂ) (K : Set ℂ) :
    frontier (e '' K) = e '' frontier K :=
  (e.toHomeomorph.image_frontier K).symm

theorem sym_frame (e : ℂ ≃L[ℝ] ℂ) (K : Set ℂ) : sym (e '' K) = e '' sym K := by
  ext x
  constructor
  · rintro ⟨_, ⟨p,hp,rfl⟩, _, ⟨q,hq,rfl⟩, h⟩
    refine ⟨e.symm x, ⟨p,hp,q,hq,?_⟩, e.apply_symm_apply x⟩
    apply e.injective
    rw [map_sub, two_mul, map_add, e.apply_symm_apply, h, two_mul]
  · rintro ⟨x, ⟨p,hp,q,hq,h⟩, rfl⟩
    refine ⟨e p, mem_image_of_mem _ hp, e q, mem_image_of_mem _ hq, ?_⟩
    rw [← map_sub, h, two_mul, map_add, two_mul]

theorem Seg.frame_image {x p : ℂ} (hp : Seg K x p) (e : ℂ ≃L[ℝ] ℂ) :
    Seg (e '' K) (e x) (e p) :=
  ⟨mem_image_of_mem _ hp.1, by rw [← map_add]; exact mem_image_of_mem _ hp.2⟩

theorem Seg.frame_frontier {x p : ℂ} (hp : Seg (frontier K) x p) (e : ℂ ≃L[ℝ] ℂ) :
    Seg (frontier (e '' K)) (e x) (e p) := by
  rw [frontier_frame]
  exact hp.frame_image e

theorem ChordBound.linear_image (hb : ChordBound K d) (e : ℂ ≃L[ℝ] ℂ) {r : ℝ}
    (he : ∀ x y, det (e x) (e y) = r * det x y) : ChordBound (e '' K) (|r| * d) := by
  intro x hx
  rw [sym_frame, frontier_frame] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨p,q,hp,hq,hd⟩ := hb u hu
  rcases le_total 0 r with hr | hr
  · refine ⟨e p, e q, hp.frame_image e, hq.frame_image e, ?_⟩
    rw [← map_sub, he, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hd hr
  · refine ⟨e q, e p, hq.frame_image e, hp.frame_image e, ?_⟩
    rw [← map_sub, he, abs_of_nonpos hr]
    have hneg : det u (q - p) = -det u (p - q) := by
      simp only [det, Complex.sub_re, Complex.sub_im]
      ring
    rw [hneg, mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonneg_left hd (neg_nonneg.mpr hr)

theorem ChordBound.frame_image (hb : ChordBound K d) (h : det z w ≠ 0) :
    ChordBound (frame z w h '' K) (|det z w| * d) :=
  hb.linear_image _ (det_frame h)

theorem ChordBound.frame_symm_image (hb : ChordBound K d) (h : det z w ≠ 0) :
    ChordBound ((frame z w h).symm '' K) (d / |det z w|) := by
  have he : ∀ x y, det ((frame z w h).symm x) ((frame z w h).symm y) =
      (det z w)⁻¹ * det x y := by
    intro x y
    rw [det_frame_symm, div_eq_mul_inv, mul_comm]
  simpa only [abs_inv, div_eq_mul_inv, mul_comm] using hb.linear_image _ he

end
end Pessimal
