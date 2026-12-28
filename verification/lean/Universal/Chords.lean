module

public import Universal.Translate
public import Packing.Extrema
import Mathlib.Tactic.Module

@[expose] public section

/- Geometry of an extremal pair of equal parallel chords.
The statements here do not need differentiability of the boundary. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {p q z w u : ℂ}

theorem Body.mem_of_frontier (hK : Body K) {x : ℂ} (h : x ∈ frontier K) : x ∈ K :=
  hK.compact.isClosed.frontier_subset h

theorem Body.seg_of_frontier (hK : Body K) (h : Seg (frontier K) z p) : Seg K z p :=
  ⟨hK.mem_of_frontier h.1, hK.mem_of_frontier h.2⟩

theorem Body.segment_mem (hK : Body K) (hp : p ∈ K) (hq : p + z ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p + t • z ∈ K := by
  convert hK.convex hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _) using 1
  module

private theorem chord_le_one (hK : Body K) (hs : StrictConvex ℝ K)
    (hp : Seg (frontier K) z p) (hz : z ≠ 0)
    {t : ℝ} (ht : p + t • z ∈ K) : t ≤ 1 := by
  by_contra! h
  have ht0 : 0 < t := lt_trans zero_lt_one h
  have h1 : 0 < t⁻¹ := inv_pos.mpr ht0
  have h2 : 0 < 1-t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have hn : p ≠ p + t • z := by
    intro he
    have hx : t • z = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    exact hz ((smul_eq_zero.mp hx).resolve_left ht0.ne')
  have hi := hs (hK.mem_of_frontier hp.1) ht hn h2 h1 (sub_add_cancel _ _)
  rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
    inv_mul_cancel₀ ht0.ne', one_smul] at hi
  exact hp.2.2 hi

/-- On a strictly convex body a chord with both ends on the frontier
occupies the entire section. -/
theorem Body.full_section (hK : Body K) (hs : StrictConvex ℝ K)
    (hp : Seg (frontier K) z p) (hz : z ≠ 0)
    {t : ℝ} (ht : p + t • z ∈ K) : t ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, chord_le_one hK hs hp hz ht⟩
  have ha : Seg (frontier K) (-z) (p+z) := ⟨hp.2, by simpa using hp.1⟩
  have hc : p+z+(1-t) • (-z) ∈ K := by
    convert ht using 1
    module
  have h := chord_le_one hK hs ha (neg_ne_zero.mpr hz) hc
  linarith

private theorem small_interior_motion {f : ℝ → ℂ} (hf : Continuous f)
    (hp : f 0 ∈ interior K) : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ K :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hp))

private theorem extreme_start (hK : Body K) (hp : Seg K z p)
    (h : ∀ t : ℝ, 0 < t → ∀ s : ℝ, ¬ Seg K z (p+t • u+s • z)) :
    p ∈ frontier K := by
  refine ⟨subset_closure hp.1, ?_⟩
  intro hi
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • u ∈ K :=
    small_interior_motion (by fun_prop) (by simpa using hi)
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, p+(t*t) • u+(-t) • z ∈ K :=
    small_interior_motion (by fun_prop) (by simpa using hi)
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ha', hb', hc', hd'⟩ := (ha.and (hb.and (hc.and hd))).exists
  apply h _ (mul_pos hd' hd') (-t)
  refine ⟨hb', ?_⟩
  convert hK.convex hp.2 ha' (sub_nonneg.mpr hc'.le) hd'.le (sub_add_cancel _ _) using 1
  module

private theorem extreme_ends (hK : Body K) (hp : Seg K z p)
    (h : ∀ t : ℝ, 0 < t → ∀ s : ℝ, ¬ Seg K z (p+t • u+s • z)) :
    Seg (frontier K) z p := by
  refine ⟨extreme_start hK hp h, ?_⟩
  have hq : Seg K (-z) (p+z) := ⟨hp.2, by simpa using hp.1⟩
  apply extreme_start (u := u) hK hq
  intro t ht s hs
  apply h t ht (-s)
  constructor
  · convert hs.2 using 1
    module
  · convert hs.1 using 1
    module

/-- Feasible extremal transverse chord positions, ordered from top to bottom. -/
structure ChordPair (K : Set ℂ) (z p q : ℂ) : Prop where
  top : Seg K z p
  bot : Seg K z q
  pos : 0 < det z (p-q)
  best : ∀ p' q', Seg K z p' → Seg K z q' → det z (p'-q') ≤ det z (p-q)

namespace ChordPair

theorem ne (h : ChordPair K z p q) : p ≠ q := by
  intro hp
  have := h.pos
  simp [hp, det] at this

theorem shift_ne (h : ChordPair K z p q) : z ≠ 0 := by
  intro he
  have := h.pos
  simp [he, det] at this

theorem top_frontier (h : ChordPair K z p q) (hK : Body K) :
    Seg (frontier K) z p := by
  apply extreme_ends (u := p-q) hK h.top
  intro t ht s hr
  have hd := h.best _ _ hr h.bot
  have he : det z (p+t • (p-q)+s • z-q) = det z (p-q)+t*det z (p-q) := by
    simp only [det, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [he] at hd
  exact (not_lt_of_ge hd) (lt_add_of_pos_right _ (mul_pos ht h.pos))

theorem bot_frontier (h : ChordPair K z p q) (hK : Body K) :
    Seg (frontier K) z q := by
  apply extreme_ends (u := q-p) hK h.bot
  intro t ht s hr
  have hd := h.best _ _ h.top hr
  have he : det z (p-(q+t • (q-p)+s • z)) = det z (p-q)+t*det z (p-q) := by
    simp only [det, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [he] at hd
  exact (not_lt_of_ge hd) (lt_add_of_pos_right _ (mul_pos ht h.pos))

theorem unique (h : ChordPair K z p q) (hK : Body K) (hs : StrictConvex ℝ K)
    {p' q' : ℂ} (h' : ChordPair K z p' q') : p = p' ∧ q = q' := by
  have hdet := le_antisymm (h.best _ _ h'.top h'.bot) (h'.best _ _ h.top h.bot)
  have hh : (0:ℝ) < 1/2 := by norm_num
  have he : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  let mid (x y : ℂ) := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hmid : ∀ {x y : ℂ}, Seg K z x → Seg K z y → Seg K z (mid x y) := by
    intro x y hx hy
    refine ⟨hK.convex hx.1 hy.1 hh.le hh.le he, ?_⟩
    convert hK.convex hx.2 hy.2 hh.le hh.le he using 1
    unfold mid
    module
  have hm : ChordPair K z (mid p p') (mid q q') := by
    have hd : det z (mid p p' - mid q q') = det z (p-q) := by
      unfold mid
      simp only [det, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] at hdet ⊢
      linarith
    refine ⟨hmid h.top h'.top, hmid h.bot h'.bot, hd.symm ▸ h.pos, ?_⟩
    intro a b ha hb
    rw [hd]
    exact h.best _ _ ha hb
  constructor
  · by_contra hp
    exact (hm.top_frontier hK).1.2 (hs h.top.1 h'.top.1 hp hh hh he)
  · by_contra hq
    exact (hm.bot_frontier hK).1.2 (hs h.bot.1 h'.bot.1 hq hh hh he)

end ChordPair

theorem Body.exists_chordPair (hK : Body K) (hz : z ∈ sym K) (hz0 : z ≠ 0) :
    ∃ p q, ChordPair K z p q := by
  obtain ⟨p,q,hp,hq,hf⟩ := hK.exists_F hz
  refine ⟨p,q,hp,hq, ?_, ?_⟩
  · rw [hf]
    exact hK.F_pos hz hz0
  · intro a b ha hb
    rw [hf]
    exact hK.det_le_F ha hb

theorem ChordPair.eq_F (h : ChordPair K z p q) (hK : Body K) :
    det z (p-q) = F K z := by
  obtain ⟨a,b,ha,hb,hf⟩ := hK.exists_F_of_seg h.top
  exact le_antisymm (hK.det_le_F h.top h.bot) (hf ▸ h.best _ _ ha hb)

/-- A given nonzero chord vector has a realization with both endpoints
on the frontier, including when it realizes the maximal chord length. -/
theorem Body.frontier_chord (hK : Body K) (hp : Seg K z p) (hz : z ≠ 0) :
    ∃ x, Seg (frontier K) z x := by
  obtain ⟨a,b,ha,hb,he⟩ := hK.exists_F_of_seg hp
  refine ⟨a,extreme_ends (u := Complex.I*z) hK ha ?_⟩
  intro t ht s hs
  have hl := hK.det_le_F hs hb
  have hh : det z (a + t • (Complex.I*z) + s • z - b) =
      det z (a-b) + t * ‖z‖^2 := by
    simp [det,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [hh,he] at hl
  exact (not_lt_of_ge hl) (lt_add_of_pos_right _ (mul_pos ht (pow_pos (norm_pos_iff.mpr hz) _)))

theorem Body.double_frontier_chord (hK : Body K) (hz : z ∈ sym K) (hz0 : z ≠ 0) :
    ∃ x, Seg (frontier K) (2*z) x := by
  obtain ⟨a,ha,b,hb,he⟩ := hz
  exact hK.frontier_chord (p := b) ⟨hb,by rwa [← he, add_sub_cancel]⟩
    (mul_ne_zero two_ne_zero hz0)

end
end Pessimal
