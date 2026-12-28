module

public import Universal.Maximum

@[expose] public section

/- The two parallel chord pairs in a strictly convex body. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {p q z w : ℂ} {d : ℝ}

theorem sym_mem_neg (hz : z ∈ sym K) : -z ∈ sym K := by
  obtain ⟨p,hp,q,hq,h⟩ := hz
  refine ⟨q,hq,p,hp,?_⟩
  rw [mul_neg, ← h, neg_sub]

theorem ChordPair.stationary (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) (hz : z ∈ sym K) (hw : w ∈ sym K)
    (hd : 0 < d) (hb : ChordBound K d) (hm : 0 < det z w)
    (hmax : ∀ u ∈ sym K, det u w * Real.exp (covArea K u / d) ≤
      det z w * Real.exp (covArea K z / d)) :
    p = q + (d / det z w) • w := by
  let L (u : ℂ) := d * det u w + det z w * det (p-q) u
  have hL (u : ℂ) (hu : u ∈ sym K) : L u ≤ L z := by
    have he := h.exp_deriv_nonpos hK hs hz hd hmax hu
    have e1 : det (u-z) w = det u w - det z w := by
      simp only [det, Complex.sub_re, Complex.sub_im]
      ring
    have e2 : det (p-q) (u-z) = det (p-q) u - det (p-q) z := by
      simp only [det, Complex.sub_re, Complex.sub_im]
      ring
    rw [e1,e2] at he
    unfold L
    linarith
  have hLz : L z = det z w * (d-det z (p-q)) := by
    unfold L
    rw [show det (p-q) z = -det z (p-q) by unfold det; ring]
    ring
  have he : L z = 0 := by
    apply le_antisymm
    · by_cases hi : z ∈ interior (sym K)
      · have hc : Continuous (fun t : ℝ => t • z) := by fun_prop
        have hin : (1:ℝ) • z ∈ interior (sym K) := by simpa using hi
        have ht := ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))).eventually
          (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hin))
        obtain ⟨t,ht',ht0⟩ := (ht.and eventually_mem_nhdsWithin).exists
        have hl := hL _ ht'
        have htL : L (t • z) = t * L z := by
          simp only [L, det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
          ring
        rw [htL] at hl
        apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr (show 1 < t from ht0))
        rw [sub_mul, one_mul]
        exact sub_nonpos.mpr hl
      · obtain ⟨a,b,ha,hb',hbound⟩ := hb _ ⟨subset_closure hz,hi⟩
        rw [hLz]
        exact mul_nonpos_of_nonneg_of_nonpos hm.le
          (sub_nonpos.mpr (hbound.trans (h.best _ _ ha hb')))
    · have hl := hL _ (interior_subset hK.zero_mem_interior_sym)
      simpa [L,det] using hl
  have hd' : det z (p-q) = d := by
    rw [hLz] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm.ne')).symm
  have hw' : det (p-q) w = 0 := by
    have ha := hL w hw
    have hc := hL (-w) (sym_mem_neg hw)
    have hww : det w w = 0 := by unfold det; ring
    have hn : L (-w) = -L w := by
      simp only [L,det,Complex.neg_re,Complex.neg_im]
      ring
    rw [hn,he] at hc
    rw [he] at ha
    have hx : L w = 0 := le_antisymm ha (neg_nonpos.mp hc)
    unfold L at hx
    rw [hww, mul_zero, zero_add] at hx
    exact (mul_eq_zero.mp hx).resolve_left hm.ne'
  have hf := frame_decompose hm.ne' 0 (p-q)
  rw [sub_zero, hw', hd', zero_div, zero_smul, zero_add, zero_add] at hf
  rw [hf, add_sub_cancel]

/-- A horizontal and a vertical rectangle in the coordinates with basis `z,w`.
The two vectors belong to the half difference body, so their doubles are
also chord vectors of the body. -/
theorem Body.two_rectangles (hK : Body K) (hs : StrictConvex ℝ K)
    (hd : 0 < d) (hb : ChordBound K d) :
    ∃ z ∈ sym K, ∃ w ∈ sym K, 0 < det z w ∧
      ∃ p q, Seg (frontier K) z p ∧ Seg (frontier K) z (p + (d / det z w) • w) ∧
        Seg (frontier K) w q ∧ Seg (frontier K) w (q - (d / det z w) • z) := by
  obtain ⟨z,hz,w,hw,hm,h1,h2⟩ := hK.exists_covObjective_max hs hd
  have hneg : det w (-z) = det z w := by
    simp only [det,Complex.neg_re,Complex.neg_im]
    ring
  obtain ⟨a,p,hp⟩ := hK.exists_chordPair hz (by
    intro h
    simp [h,det] at hm)
  obtain ⟨b,q,hq⟩ := hK.exists_chordPair hw (by
    intro h
    simp [h,det] at hm)
  refine ⟨z,hz,w,hw,hm,p,q,hp.bot_frontier hK,?_,hq.bot_frontier hK,?_⟩
  · rw [← hp.stationary hK hs hz hw hd hb hm h1]
    exact hp.top_frontier hK
  · have he := hq.stationary hK hs hw (sym_mem_neg hz) hd hb (by rwa [hneg]) h2
    rw [hneg, smul_neg, ← sub_eq_add_neg] at he
    rw [← he]
    exact hq.top_frontier hK

end
end Pessimal
