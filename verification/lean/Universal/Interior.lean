module

public import Universal.Chords
import Mathlib.Tactic.Module

@[expose] public section

/- Chord pairs on the punctured interior of the full difference body. -/
namespace Pessimal
noncomputable section
open Set Filter Topology
open scoped Pointwise

variable {K : Set ℂ} {p q z : ℂ}

theorem Body.interior_chord (hK : Body K) (hz : z ∈ interior (K-K)) :
    ∃ p, Seg (interior K) z p := by
  obtain ⟨c,hc⟩ := hK.interior_nonempty
  have hm : (1:ℝ) • z ∈ interior (K-K) := by simpa
  have h₁ : Continuous (fun t : ℝ => t • z) := by fun_prop
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 1, t • z ∈ K-K :=
    ((h₁.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hm))
  obtain ⟨t,ho,ht⟩ := (h₂.and eventually_mem_nhdsWithin).exists
  obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp ho
  have ht' : 1 < t := ht
  have hp : 0 < t := zero_lt_one.trans ht'
  have hr := inv_pos.mpr hp
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht')
  have hs (x : ℂ) (hx : x ∈ K) : t⁻¹ • x + (1-t⁻¹) • c ∈ interior K :=
    hK.convex.combo_self_interior_mem_interior hx hc hr.le hd (by ring)
  refine ⟨_,hs b hb,?_⟩
  have hf : t⁻¹ • a - t⁻¹ • b = z := by rw [← smul_sub,he,inv_smul_smul₀ hp.ne']
  rw [← hf]
  convert hs a ha using 1
  abel

theorem Body.chordPair_of_pos (hK : Body K) (hp : Seg K z p) (hq : Seg K z q)
    (hd : 0 < det z (p-q)) : ∃ pp qq, ChordPair K z pp qq := by
  obtain ⟨a,b,ha,hb,he⟩ := hK.exists_F_of_seg hp
  refine ⟨a,b,ha,hb,?_,?_⟩
  · rw [he]
    exact hd.trans_le (hK.det_le_F hp hq)
  · intro x y hx hy
    rw [he]
    exact hK.det_le_F hx hy

theorem Body.interior_pair (hK : Body K) (hz : z ∈ interior (K-K)) (hz0 : z ≠ 0) :
    ∃ p q, ChordPair K z p q := by
  obtain ⟨p,hp,hq⟩ := hK.interior_chord hz
  let u (t : ℝ) := p + t • (Complex.I*z)
  have h₁ : ∀ᶠ t in 𝓝[>] 0, u t ∈ K := by
    have hc : Continuous u := by unfold u; fun_prop
    have hm : u 0 ∈ interior K := by simpa [u] using hp
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hm))
  have h₂ : ∀ᶠ t in 𝓝[>] 0, u t + z ∈ K := by
    have hc : Continuous (fun t => u t + z) := by unfold u; fun_prop
    have hm : u 0 + z ∈ interior K := by simpa [u] using hq
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hm))
  obtain ⟨t,ht,hu,hv⟩ := (eventually_mem_nhdsWithin.and (h₁.and h₂)).exists
  refine hK.chordPair_of_pos (p := u t) (q := p) (z := z) ⟨hu,hv⟩
    ⟨interior_subset hp,interior_subset hq⟩ ?_
  have he : det z (u t - p) = t * ‖z‖^2 := by
    simp [det,u,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [he]
  exact mul_pos (show 0 < t from ht) (pow_pos (norm_pos_iff.mpr hz0) _)

theorem ChordPair.eventual_larger (h : ChordPair K z p q) (hs : StrictConvex ℝ K)
    {a : ℝ} (ha : a < det z (p-q)) :
    ∀ᶠ u in 𝓝 z, ∃ x y, Seg K u x ∧ Seg K u y ∧ a < det u (x-y) := by
  let g (x y : ℂ) (t : ℝ) := (1-t) • x + t • y
  have h₁ : ∀ᶠ t in 𝓝[>] 0, a < det z (g p q t - g q p t) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (show Continuous (fun t => det z (g p q t - g q p t)) by unfold g det; fun_prop)).mem_nhds
      (by simpa [g] using ha))
  obtain ⟨t,ht,h1,h0⟩ := (h₁.and (((eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  have ht0 : 0 < t := h0
  have hm {x y : ℂ} (hx : Seg K z x) (hy : Seg K z y) (hne : x ≠ y) :
      ∀ᶠ u in 𝓝 z, Seg K u (g x y t) := by
    have hne' : x+z ≠ y+z := fun e => hne (add_right_cancel e)
    have hp := hs hx.1 hy.1 hne (sub_pos.mpr h1) ht0 (sub_add_cancel _ _)
    have hq := hs hx.2 hy.2 hne' (sub_pos.mpr h1) ht0 (sub_add_cancel _ _)
    have hh : g x y t + z ∈ interior K := by
      convert hq using 1
      unfold g
      module
    have hc : Continuous (fun u => g x y t + u) := by fun_prop
    exact ((hc.tendsto z).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hh))).mono
      (fun _ hu => ⟨interior_subset hp,hu⟩)
  have hh : ∀ᶠ u in 𝓝 z, a < det u (g p q t - g q p t) :=
    (isOpen_lt continuous_const
      (show Continuous (fun u => det u (g p q t - g q p t)) by unfold det; fun_prop)).mem_nhds ht
  filter_upwards [hm h.top h.bot h.ne,hm h.bot h.top h.ne.symm,hh] with u hp hq hu
  exact ⟨_,_,hp,hq,hu⟩

end
end Pessimal
