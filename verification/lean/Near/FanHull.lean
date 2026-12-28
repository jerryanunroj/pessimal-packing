module

public import Near.Rays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Combinatorial cyclic order suffices to enclose the origin and recover
all points satisfying the seven supporting half-plane inequalities. -/
namespace Pessimal.Near
noncomputable section
open Set

variable {M : Shape}

private theorem center_triangle {a b c : ℂ} (ha : 0 < det a b)
    (hb : 0 < det b c) (hc : 0 < det c a) :
    (0 : ℂ) ∈ tri a b c ∧ IsOpen (tri a b c) := by
  let d := det (b-a) (c-a)
  have he : d = det a b + det b c + det c a := by
    simp only [d,det,Complex.sub_re,Complex.sub_im]; ring
  have hd : 0 < d := by rw [he]; positivity
  refine ⟨⟨det c a/d,det a b/d,div_pos hc hd,div_pos ha hd,?_,?_⟩,
    tri_open hd.ne'⟩
  · rw [← add_div,div_lt_iff₀ hd]; linarith
  · apply Complex.ext <;>
      simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;>
      field_simp <;> rw [he] <;> unfold det <;> ring

theorem Ordered.center (ho : Ordered M) : (0 : ℂ) ∈ interior (convexHull ℝ (range M)) := by
  obtain ⟨hz,hopen⟩ := center_triangle (a := M 0) (b := M 2) (c := M 5)
    (ho 0).2.1 (ho 2).2.2 (ho 5).2.1
  have hm (i : Fin 7) := subset_convexHull ℝ (range M) (mem_range_self i)
  exact interior_maximal (tri_subset (convex_convexHull ℝ (range M))
    (hm 0) (hm 2) (hm 5)) hopen hz

private theorem cyclic_cross {f : Fin 7 → ℝ} {p q r : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (he : p*f 0 + q*f 2 + r*f 5 = 0) :
    ∃ i, 0 ≤ f i ∧ f (i+1) ≤ 0 := by
  by_contra! h
  rcases le_or_gt 0 (f 0) with h0|h0
  · have h1 : 0 < f 1 := h 0 h0
    have h2 : 0 < f 2 := h 1 h1.le
    have h3 : 0 < f 3 := h 2 h2.le
    have h4 : 0 < f 4 := h 3 h3.le
    have h5 : 0 < f 5 := h 4 h4.le
    linarith only [he,mul_nonneg hp.le h0,mul_pos hq h2,mul_pos hr h5]
  · have h' (i : Fin 7) (hi : f (i+1) < 0) : f i < 0 :=
      lt_of_not_ge (fun hh => hi.not_ge (h i hh).le)
    have h6 : f 6 < 0 := h' 6 h0
    have h5 : f 5 < 0 := h' 5 h6
    have h4 : f 4 < 0 := h' 4 h5
    have h3 : f 3 < 0 := h' 3 h4
    have h2 : f 2 < 0 := h' 2 h3
    linarith only [he,mul_neg_of_pos_of_neg hp h0,mul_neg_of_pos_of_neg hq h2,
      mul_neg_of_pos_of_neg hr h5]

theorem Ordered.sector (ho : Ordered M) (z : ℂ) :
    ∃ i, 0 ≤ det (M i) z ∧ 0 ≤ det z (M (i+1)) := by
  have h1 : 0 < det (M 2) (M 5) := (ho 2).2.2
  have h2 : 0 < det (M 5) (M 0) := (ho 5).2.1
  have h3 : 0 < det (M 0) (M 2) := (ho 0).2.1
  obtain ⟨i,hi,hi'⟩ := cyclic_cross (f := fun j => det (M j) z) h1 h2 h3
    (by unfold det; ring)
  exact ⟨i,hi,by unfold det at hi' ⊢; linarith⟩

private theorem convex_triangle {K : Set ℂ} (h : Convex ℝ K)
    {x y : ℂ} (h0 : (0:ℂ) ∈ K) (hx : x ∈ K) (hy : y ∈ K)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) :
    p • x + q • y ∈ K := by
  rcases (add_nonneg hp hq).eq_or_lt with he|he
  · rw [show p = 0 by linarith,show q = 0 by linarith,zero_smul,zero_smul,add_zero]
    exact h0
  have hm := h hx hy (div_nonneg hp he.le) (div_nonneg hq he.le)
    (by rw [← add_div,div_self he.ne'])
  have ha := h.smul_mem_of_zero_mem h0 hm ⟨he.le,hs⟩
  rwa [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne'] at ha

theorem Ordered.complete (ho : Ordered M) {z : ℂ}
    (hz : ∀ i, det z (side M i) ≤ base M i) : z ∈ convexHull ℝ (range M) := by
  obtain ⟨i,hl,hr⟩ := ho.sector z
  have hp : 0 < det (M i) (M (i+1)) := (ho i).1
  have hm (j : Fin 7) := subset_convexHull ℝ (range M) (mem_range_self j)
  have he : det z (M (i+1)) + det (M i) z = det z (side M i) := by
    simp only [side,det,Complex.sub_re,Complex.sub_im]; ring
  have hw := convex_triangle (convex_convexHull ℝ _) (interior_subset ho.center)
    (hm i) (hm (i+1)) (div_nonneg hr hp.le) (div_nonneg hl hp.le)
    (by rw [← add_div,he,div_le_iff₀ hp,one_mul]; exact hz i)
  have hf := (frame _ _ hp.ne').apply_symm_apply z
  rw [frame_apply,frame_symm_re,frame_symm_im] at hf
  exact hf ▸ hw

end
end Pessimal.Near

