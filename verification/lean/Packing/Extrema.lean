module

public import Packing.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Pessimal
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K : Set ℂ} {z x y p q : ℂ}

theorem Body.sym_compact (h : Body K) : IsCompact (sym K) := by
  let f : ℂ × ℂ → ℂ := fun a => (a.1 - a.2) / 2
  have he : sym K = f '' (K ×ˢ K) := by
    ext z
    constructor
    · rintro ⟨p,hp,q,hq,e⟩
      exact ⟨(p,q),⟨hp,hq⟩,by change (p - q) / 2 = z; rw [e]; ring⟩
    · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
      exact ⟨p,hp,q,hq,by change p - q = 2 * ((p-q)/2); ring⟩
  rw [he]
  exact (h.compact.prod h.compact).image (by unfold f; fun_prop)

theorem Body.sym_closed (h : Body K) : IsClosed (sym K) := h.sym_compact.isClosed

theorem Body.sym_convex (h : Body K) : Convex ℝ (sym K) := by
  rintro z ⟨p,hp,q,hq,ep⟩ w ⟨r,hr,s,hs,er⟩ a b ha hb hab
  refine ⟨_,h.convex hp hr ha hb hab,_,h.convex hq hs ha hb hab,?_⟩
  calc
    _ = a • (p-q) + b • (r-s) := by simp only [smul_sub]; abel
    _ = _ := by rw [ep,er]; simp only [Complex.real_smul]; ring

theorem interior_sym_of_endpoints (hp : p ∈ interior K) (hq : q ∈ K)
    (e : p - q = 2*z) : z ∈ interior (sym K) := by
  apply mem_interior.mpr
  refine ⟨(fun w : ℂ => 2*w + q) ⁻¹' interior K, ?_,
    isOpen_interior.preimage (by fun_prop), ?_⟩
  · intro w hw
    exact ⟨_,interior_subset hw,q,hq,by simp⟩
  · change 2*z + q ∈ interior K
    rwa [← e,sub_add_cancel]

theorem Body.zero_mem_interior_sym (h : Body K) : (0 : ℂ) ∈ interior (sym K) := by
  obtain ⟨p,hp⟩ := h.interior_nonempty
  exact interior_sym_of_endpoints hp (interior_subset hp) (by simp)

theorem Body.sym_frontier_nonempty (h : Body K) : (frontier (sym K)).Nonempty := by
  exact nonempty_frontier_iff.mpr ⟨⟨0,interior_subset h.zero_mem_interior_sym⟩,h.sym_compact.ne_univ⟩

theorem Body.sym_frontier_compact (h : Body K) : IsCompact (frontier (sym K)) :=
  h.sym_compact.of_isClosed_subset isClosed_frontier h.sym_closed.frontier_subset

theorem Body.ne_zero_of_mem_frontier_sym (h : Body K)
    (hz : z ∈ frontier (sym K)) : z ≠ 0 := by
  rintro rfl
  exact hz.2 h.zero_mem_interior_sym

theorem Body.exists_interior_seg (h : Body K) (hz : z ∈ sym K) :
    ∃ p, Seg (interior K) z p := by
  obtain ⟨p,hp,q,hq,e⟩ := hz
  obtain ⟨x,hx⟩ := h.interior_nonempty
  have f {a : ℂ} (ha : a ∈ K) : (1/2:ℝ) • x + (1/2:ℝ) • a ∈ interior K :=
    h.convex.combo_interior_self_mem_interior hx ha (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_,f hq,?_⟩
  rw [show (1/2:ℝ) • x + (1/2:ℝ) • q + z = (1/2:ℝ) • x + (1/2:ℝ) • p by
    rw [show p = 2*z+q by rw [← e,sub_add_cancel]]
    simp only [Complex.real_smul]
    push_cast
    ring]
  exact f hp

private theorem chord_values_compact (h : Body K) (z : ℂ) :
    IsCompact {t | ∃ p q, Seg K z p ∧ Seg K z q ∧ det z (p - q) = t} := by
  let D := K ∩ (fun p => p + z) ⁻¹' K
  let f : ℂ × ℂ → ℝ := fun r => det z (r.1 - r.2)
  have hd : IsCompact D := h.compact.inter_right (h.compact.isClosed.preimage (by fun_prop))
  have e : {t | ∃ p q, Seg K z p ∧ Seg K z q ∧ det z (p - q) = t} =
      f '' (D ×ˢ D) := by
    ext t
    exact ⟨fun ⟨p,q,hp,hq,he⟩ => ⟨(p,q),⟨hp,hq⟩,he⟩,
      fun ⟨r,hr,he⟩ => ⟨r.1,r.2,hr.1,hr.2,he⟩⟩
  rw [e]
  exact (hd.prod hd).image (by unfold f det; fun_prop)

theorem Body.exists_F_of_seg (h : Body K) (hp : Seg K z p) :
    ∃ a b, Seg K z a ∧ Seg K z b ∧ det z (a - b) = F K z :=
  (chord_values_compact h z).sSup_mem ⟨_,p,p,hp,hp,rfl⟩

theorem Body.exists_F (h : Body K) (hz : z ∈ sym K) :
    ∃ p q, Seg K z p ∧ Seg K z q ∧ det z (p - q) = F K z := by
  obtain ⟨p,hp,hq⟩ := h.exists_interior_seg hz
  exact h.exists_F_of_seg (p := p) (z := z) ⟨interior_subset hp,interior_subset hq⟩

theorem Body.det_le_F (h : Body K) (hp : Seg K z p) (hq : Seg K z q) :
    det z (p-q) ≤ F K z :=
  le_csSup (chord_values_compact h z).bddAbove ⟨p,q,hp,hq,rfl⟩

theorem Body.F_pos (h : Body K) (hz : z ∈ sym K) (hz0 : z ≠ 0) : 0 < F K z := by
  obtain ⟨p,hp,hq⟩ := h.exists_interior_seg hz
  let g : ℝ → ℂ := fun t => p + t • (Complex.I*z)
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ∈ interior K :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
      (show Continuous g by unfold g; fun_prop)).mem_nhds (by simpa [g]))
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), g t + z ∈ interior K :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
      (show Continuous (fun t => g t + z) by unfold g; fun_prop)).mem_nhds (by simpa [g]))
  obtain ⟨t,ht,hg,hgz⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  have ht' : 0 < t := ht
  apply lt_of_lt_of_le _ (h.det_le_F (z := z) (p := g t) (q := p)
    ⟨interior_subset hg,interior_subset hgz⟩ ⟨interior_subset hp,interior_subset hq⟩)
  have e : det z (g t - p) = t * ‖z‖^2 := by
    simp [det,g,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [e]
  exact mul_pos ht' (pow_pos (norm_pos_iff.mpr hz0) _)

theorem Body.exists_interior_det_gt (h : Body K) (hz : z ∈ sym K) {a : ℝ} (ha : a < F K z) :
    ∃ p q, Seg (interior K) z p ∧ Seg (interior K) z q ∧ a < det z (p-q) := by
  obtain ⟨p,q,hp,hq,e⟩ := h.exists_F hz
  obtain ⟨r,hr⟩ := h.exists_interior_seg hz
  let g : ℝ → ℂ → ℂ := fun t x => (1-t) • x + t • r
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), a < det z (g t p - g t q) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (show Continuous (fun t => det z (g t p - g t q)) by unfold det g; fun_prop)).mem_nhds
        (by simpa [g,e] using ha))
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hg,ht'⟩ := (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  have hc {x : ℂ} (hx : Seg K z x) : Seg (interior K) z (g t x) := by
    have ht0 : 0 < t := ht
    have htn := sub_nonneg.mpr ht'.le
    refine ⟨h.convex.combo_self_interior_mem_interior hx.1 hr.1 htn ht0 (by ring),?_⟩
    rw [show g t x + z = (1-t) • (x+z) + t • (r+z) by
      simp only [g,smul_add,sub_smul,one_smul]
      abel]
    exact h.convex.combo_self_interior_mem_interior hx.2 hr.2 htn ht0 (by ring)
  exact ⟨_,_,hc hp,hc hq,hg⟩

private theorem Body.F_upper (h : Body K) {a : ℝ} (ha : F K z < a) :
    ∀ᶠ w in 𝓝[sym K] z, F K w < a := by
  let D : Set (ℂ × ℂ × ℂ) := (((sym K ×ˢ (K ×ˢ K)) ∩
    (fun r => r.2.1 + r.1) ⁻¹' K) ∩ (fun r => r.2.2 + r.1) ⁻¹' K) ∩
    {r | a ≤ det r.1 (r.2.1 - r.2.2)}
  have hd : IsCompact D := by
    unfold D
    apply IsCompact.inter_right _ (isClosed_le continuous_const (by unfold det; fun_prop))
    apply IsCompact.inter_right _ (h.compact.isClosed.preimage (by fun_prop))
    apply IsCompact.inter_right _ (h.compact.isClosed.preimage (by fun_prop))
    exact h.sym_compact.prod (h.compact.prod h.compact)
  have hn : z ∈ (Prod.fst '' D)ᶜ := by
    rintro ⟨⟨w,p,q⟩,⟨⟨⟨⟨_,hp,hq⟩,hpz⟩,hqz⟩,he⟩,hw⟩
    change w = z at hw
    subst w
    exact ha.not_ge (he.trans (h.det_le_F (p := p) (q := q) (z := z) ⟨hp,hpz⟩ ⟨hq,hqz⟩))
  have hc : ∀ᶠ w in 𝓝[sym K] z, w ∈ (Prod.fst '' D)ᶜ :=
    mem_nhdsWithin_of_mem_nhds ((hd.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [hc, eventually_mem_nhdsWithin] with w hw hw'
  obtain ⟨p,q,hp,hq,he⟩ := h.exists_F hw'
  exact lt_of_not_ge (fun hn => hw ⟨(w,p,q),⟨⟨⟨⟨hw',hp.1,hq.1⟩,hp.2⟩,hq.2⟩,hn.trans_eq he.symm⟩,rfl⟩)

theorem Body.F_continuousOn (h : Body K) : ContinuousOn (F K) (sym K) := by
  intro z hz
  apply tendsto_order.mpr
  refine ⟨?_, fun _ ha => h.F_upper ha⟩
  intro a ha
  obtain ⟨p,q,hp,hq,he⟩ := h.exists_interior_det_gt hz ha
  have g {x : ℂ} (hx : Seg (interior K) z x) :
      ∀ᶠ w in 𝓝[sym K] z, x + w ∈ interior K :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
      (show Continuous (fun w => x+w) by fun_prop)).mem_nhds hx.2)
  have gt : ∀ᶠ w in 𝓝[sym K] z, a < det w (p-q) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (show Continuous (fun w => det w (p-q)) by unfold det; fun_prop)).mem_nhds he)
  filter_upwards [g hp,g hq,gt] with w hpw hqw hw
  exact hw.trans_le (h.det_le_F (p := p) (q := q) (z := w)
    ⟨interior_subset hp.1,interior_subset hpw⟩ ⟨interior_subset hq.1,interior_subset hqw⟩)

theorem Body.F_frontier_compact (h : Body K) : IsCompact (F K '' frontier (sym K)) :=
  h.sym_frontier_compact.image_of_continuousOn (h.F_continuousOn.mono h.sym_closed.frontier_subset)

theorem Body.exists_delta (h : Body K) : ∃ z ∈ frontier (sym K), F K z = delta K :=
  h.F_frontier_compact.sInf_mem (h.sym_frontier_nonempty.image _)

theorem Body.delta_pos (h : Body K) : 0 < delta K := by
  obtain ⟨z,hz,e⟩ := h.exists_delta
  rw [← e]
  exact h.F_pos (h.sym_closed.frontier_subset hz) (h.ne_zero_of_mem_frontier_sym hz)

theorem Body.delta_le_F (h : Body K) (hz : z ∈ frontier (sym K)) : delta K ≤ F K z :=
  csInf_le h.F_frontier_compact.bddBelow ⟨z,hz,rfl⟩

theorem Body.chordBound (h : Body K) : ChordBound K (delta K) := by
  intro z hz
  obtain ⟨p,q,hp,hq,e⟩ := h.exists_F (h.sym_closed.frontier_subset hz)
  exact ⟨p,q,hp,hq,(h.delta_le_F hz).trans_eq e.symm⟩

theorem Body.chordBound_iff (h : Body K) {d : ℝ} : ChordBound K d ↔ d ≤ delta K := by
  constructor
  · intro hd
    obtain ⟨z,hz,e⟩ := h.exists_delta
    obtain ⟨p,q,hp,hq,he⟩ := hd z hz
    exact (he.trans (h.det_le_F hp hq)).trans_eq e
  · intro hd z hz
    obtain ⟨p,q,hp,hq,he⟩ := h.chordBound z hz
    exact ⟨p,q,hp,hq,hd.trans he⟩

end
end Pessimal

