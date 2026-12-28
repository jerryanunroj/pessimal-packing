module

public import Universal.Chords
public import Universal.FrameArea
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

@[expose] public section

/- The covariogram as two areas cut off by parallel lines.
To bound the first variation we will keep one line fixed. -/
namespace Pessimal
noncomputable section
open Set Filter Topology MeasureTheory

variable {K : Set ℂ} {p q z w u x c B : ℂ}

theorem frame_decompose (hn : det z B ≠ 0) (c x : ℂ) :
    c + (det (x-c) B / det z B) • z + (det z (x-c) / det z B) • B = x := by
  have he := (frame z B hn).apply_symm_apply (x-c)
  rw [frame_apply, frame_symm_re, frame_symm_im] at he
  rw [add_assoc, he, add_sub_cancel]

/-- A bound from joining a point to one on the other side of a full section. -/
theorem Body.section_cone (hK : Body K) (hs : StrictConvex ℝ K)
    (hc : Seg (frontier K) B c) (hB : B ≠ 0)
    {r a t s : ℝ} (hr : 0 < r) (ht : t ≤ 0)
    (he : c+r • z+a • B ∈ K) (hx : c+t • z+s • B ∈ K) :
    0 ≤ r*s-t*a ∧ r*s-t*a ≤ r-t := by
  have hrt : 0 < r-t := by linarith
  let f := (r*s-t*a)/(r-t)
  have heq : r / (r-t) + (-t) / (r-t) = 1 := by
    rw [← add_div, ← sub_eq_add_neg, div_self hrt.ne']
  have hm : c + f • B ∈ K := by
    convert hK.convex hx he (div_nonneg hr.le hrt.le) (div_nonneg (neg_nonneg.mpr ht) hrt.le)
      heq using 1
    apply smul_right_injective ℂ hrt.ne'
    unfold f
    simp only [smul_add, smul_smul]
    field_simp
    module
  have h := hK.full_section hs hc hB hm
  constructor
  · simpa using (le_div_iff₀ hrt).mp h.1
  · simpa using (div_le_iff₀ hrt).mp h.2

theorem Body.advance_section (hK : Body K) (hs : StrictConvex ℝ K)
    (hc : Seg (frontier K) B c) (he : Seg K B (c+z))
    (hn : det z B ≠ 0) (hx : x ∈ K) (ht : det (x-c) B / det z B ≤ 0) :
    x+z ∈ K := by
  let t := det (x-c) B / det z B
  let s := det z (x-c) / det z B
  have hB : B ≠ 0 := by intro h; simp [h,det] at hn
  have hf : c + t • z + s • B = x := frame_decompose hn c x
  have hx' : c + t • z + s • B ∈ K := hf.symm ▸ hx
  have h₀ := hK.section_cone hs hc hB (r := 1) (a := 0) zero_lt_one ht
    (by simpa using he.1) hx'
  have h₁ := hK.section_cone hs hc hB (r := 1) (a := 1) zero_lt_one ht
    (by simpa using he.2) hx'
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨by simpa using h₀.1, by linarith⟩
  have hh := hK.segment_mem he.1 he.2 hs'
  have ht' : t ≤ 0 := ht
  have htt : 0 < 1-t := by linarith
  have heq : (-t)/(1-t)+1/(1-t) = 1 := by
    rw [← add_div, add_comm, ← sub_eq_add_neg, div_self htt.ne']
  convert hK.convex hx' hh (div_nonneg (neg_nonneg.mpr ht') htt.le)
    (div_nonneg zero_le_one htt.le) heq using 1
  rw [← hf]
  apply smul_right_injective ℂ htt.ne'
  simp only [smul_add, smul_smul]
  field_simp
  module

/-- The area of admissible starts for a chord is the area of overlap
with a translate. -/
def covArea (K : Set ℂ) (z : ℂ) : ℝ := area {x | Seg K z x}

theorem covArea_nonneg (K : Set ℂ) (z : ℂ) : 0 ≤ covArea K z :=
  ENNReal.toReal_nonneg

theorem Body.covArea_le (hK : Body K) (z : ℂ) : covArea K z ≤ area K :=
  measureReal_mono (fun _ hx => hx.1) hK.compact.measure_ne_top

theorem covArea_eq (K : Set ℂ) (z : ℂ) :
    covArea K z = area (K ∩ ((fun x => z+x) '' K)) := by
  have he : K ∩ ((fun x => z+x) '' K) = (fun x => z+x) '' {x | Seg K z x} := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨hp, by rwa [add_comm]⟩, rfl⟩
    · rintro ⟨p, ⟨hp,hq⟩,rfl⟩
      exact ⟨by simpa only [add_comm] using hq, mem_image_of_mem _ hp⟩
  rw [he, area_shift_image]
  rfl

namespace Strip

def left (K : Set ℂ) (q B : ℂ) : Set ℂ := {x | x ∈ K ∧ det (x-q) B < 0}

def cap (K : Set ℂ) (c B : ℂ) (t : ℝ) : Set ℂ :=
  {x | x ∈ K ∧ t ≤ det (x-c) B}

def cover (K : Set ℂ) (z u q B : ℂ) : Set ℂ :=
  left K q B ∪ ((fun x => -u + x) '' cap K (q+z) B (det (u-z) B))

theorem cap_compact (hK : Body K) (c B : ℂ) (t : ℝ) :
    IsCompact (cap K c B t) := by
  exact hK.compact.inter_right (isClosed_le continuous_const
    (show Continuous (fun x => det (x-c) B) by unfold det; fun_prop))

theorem cover_area (hK : Body K) (z u q B : ℂ) :
    area (cover K z u q B) =
      area (left K q B) + area (cap K (q+z) B (det (u-z) B)) := by
  have hc := (cap_compact hK (q+z) B (det (u-z) B)).image
    (show Continuous (fun x => -u+x) by fun_prop)
  have hdis : Disjoint (left K q B)
      ((fun x => -u+x) '' cap K (q+z) B (det (u-z) B)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,hx⟩ ⟨x, ⟨_,hy⟩, rfl⟩
    simp only [det, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im] at hx hy
    linarith
  have hL : volume (left K q B) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) hK.compact.measure_ne_top
  unfold cover
  rw [show ∀ s t : Set ℂ, Disjoint s t → MeasurableSet t →
      volume s ≠ ⊤ → volume t ≠ ⊤ → area (s∪t) = area s + area t from
      fun _ _ hd hm hl hr => measureReal_union hd hm hl hr]
  · rw [area_shift_image]
  · exact hdis
  · exact hc.isClosed.measurableSet
  · exact hL
  · exact hc.measure_ne_top

theorem covArea_le (hK : Body K) (z u q B : ℂ) :
    covArea K u ≤ area (left K q B) + area (cap K (q+z) B (det (u-z) B)) := by
  rw [← cover_area hK]
  have hf : volume (cover K z u q B) ≠ ⊤ := by
    have hc := (cap_compact hK (q+z) B (det (u-z) B)).image
      (show Continuous (fun x => -u+x) by fun_prop)
    exact measure_ne_top_of_subset (Set.union_subset_union (fun _ hx => hx.1) (Set.Subset.refl _))
      (hK.compact.union hc).measure_ne_top
  apply measureReal_mono _ hf
  rintro x ⟨hx,hy⟩
  rcases lt_or_ge (det (x-q) B) 0 with h | h
  · exact Or.inl ⟨hx,h⟩
  · refine Or.inr ⟨x+u, ⟨hy,?_⟩, by simp⟩
    simp only [det, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith

theorem covArea_exact (hK : Body K) (hs : StrictConvex ℝ K) (h : ChordPair K z p q) :
    covArea K z = area (left K q (p-q)) + area (cap K (q+z) (p-q) 0) := by
  apply le_antisymm
  · simpa only [sub_self, show det 0 (p-q) = 0 by simp [det]] using
      covArea_le hK z z q (p-q)
  have hl : Seg (frontier K) (p-q) q :=
    ⟨(h.bot_frontier hK).1, by simpa using (h.top_frontier hK).1⟩
  have hr : Seg (frontier K) (p-q) (q+z) := by
    refine ⟨(h.bot_frontier hK).2, ?_⟩
    rw [show q+z+(p-q) = p+z by abel]
    exact (h.top_frontier hK).2
  have he := cover_area hK z z q (p-q)
  rw [sub_self, show det 0 (p-q) = 0 by simp [det]] at he
  rw [← he]
  have hf : volume {x | Seg K z x} ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) hK.compact.measure_ne_top
  apply measureReal_mono _ hf
  rintro _ (⟨hx,ht⟩ | ⟨x, ⟨hx,ht⟩, rfl⟩)
  · exact ⟨hx, hK.advance_section hs hl (hK.seg_of_frontier hr) h.pos.ne' hx
      (div_nonpos_of_nonpos_of_nonneg ht.le h.pos.le)⟩
  · have hd : det (-z) (p-q) < 0 := by
      have hneg : det (-z) (p-q) = -det z (p-q) := by simp [det]; ring
      exact hneg ▸ neg_neg_of_pos h.pos
    have he' : Seg K (p-q) (q+z+(-z)) := by simpa using hK.seg_of_frontier hl
    have ht' : 0 ≤ det (x-(q+z)) (p-q) := by simpa [det] using ht
    have hm := hK.advance_section hs hr he' hd.ne hx
      (div_nonpos_of_nonneg_of_nonpos ht' hd.le)
    exact ⟨by simpa [add_comm] using hm, by simpa using hx⟩

end Strip
end
end Pessimal
