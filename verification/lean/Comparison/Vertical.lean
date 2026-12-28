module

public import Comparison.Extend

@[expose] public section

/- The vertical test. The arithmetic--harmonic mean comparison is
written without division, including zero weights and zero abscissas. -/
namespace Pessimal.Comparison
noncomputable section
open Set Complex

variable {K : Set ℂ} {k l : ℝ} {a b p q z : ℂ}

private theorem weighted_support {p q x a b s t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : 0 ≤ p*x+s*a) (h2 : 0 ≤ q*x+t*b) :
    0 ≤ x + (s+t)*(p*a+q*b) := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    rw [zero_add] at he
    subst q
    linarith only [h2,mul_nonneg hs hb]
  rcases hq.eq_or_lt with hq | hq
  · subst q
    rw [add_zero] at he
    subst p
    linarith only [h1,mul_nonneg ht ha]
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha,mul_zero,add_zero] at h1
    have hx : 0 ≤ x := nonneg_of_mul_nonneg_right h1 hp
    rw [← ha,mul_zero,zero_add]
    exact add_nonneg hx (mul_nonneg (add_nonneg hs ht) (mul_nonneg hq.le hb))
  have hd : 0 < p*b+q*a := add_pos_of_nonneg_of_pos (mul_nonneg hp.le hb) (mul_pos hq ha)
  have hc : (p*a+q*b)*(p*b+q*a) = a*b+p*q*(a-b)^2 := by
    calc
      _ = (p+q)^2*a*b+p*q*(a-b)^2 := by ring
      _ = _ := by rw [he,one_pow,one_mul]
  apply nonneg_of_mul_nonneg_left _ hd
  rw [add_mul,mul_assoc,hc]
  linarith only [mul_nonneg h1 hb,mul_nonneg h2 ha.le,
    mul_nonneg (add_nonneg hs ht) (mul_nonneg (mul_nonneg hp.le hq.le) (sq_nonneg (a-b)))]

def pivot (a b : ℂ) : ℝ := (a.im-1)*a.re + (-b.im)*b.re

theorem Tips.pivot_bounds (h : Tips K k a b) : pivot a b ∈ Icc 0 k := by
  have hp := sub_nonneg.mpr h.above
  have hq := neg_nonneg.mpr h.below
  refine ⟨add_nonneg (mul_nonneg hp h.top_re.1) (mul_nonneg hq h.bottom_re.1),?_⟩
  unfold pivot
  apply (add_le_add (mul_le_mul_of_nonneg_left h.top_re.2 hp)
    (mul_le_mul_of_nonneg_left h.bottom_re.2 hq)).trans
  rw [← add_mul,show (a.im-1)+ -b.im = 1 by linarith [h.span],one_mul]

namespace Stack

/-- The projected interval of possible starting abscissas of a vertical
chord. Its width is k(2-l), independent of the horizontal offsets of the
two tips. -/
theorem vertical_interval (h : Stack K k) (ht : Tips K k a b) (hl : l ≤ 1)
    (hz : Seg K (l • I) z) :
    z.re ∈ Icc (-(1-l)*pivot a b) (k+(1-l)*(k-pivot a b)) := by
  by_cases hmid : z.re ∈ Icc 0 k
  · have hp := ht.pivot_bounds
    rw [neg_mul]
    exact ⟨(neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hl) hp.1)).trans hmid.1,
      hmid.2.trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hp.2)))⟩
  have h0 : 0 ≤ z.im := le_of_not_gt (fun he => hmid (h.below_strip hz.1 he))
  have h1 : (z + l • I).im ≤ 1 := by
    by_contra! he
    apply hmid
    simpa using h.above_strip hz.2 he
  have htop := h.cone_top ht hz.2 h1
  have hbot := h.cone_bottom ht hz.1 h0
  simp only [add_re,smul_re,I_re,smul_eq_mul,mul_zero,add_zero,add_im,smul_im,I_im,mul_one]
    at htop h1
  have hp := sub_nonneg.mpr ht.above
  have hq := neg_nonneg.mpr ht.below
  have he : a.im-1 + -b.im = 1 := by linarith only [ht.span]
  have hL := weighted_support hp hq he ht.top_re.1 ht.bottom_re.1
    (sub_nonneg.mpr h1) h0 htop.1 hbot.1
  have hR := weighted_support hp hq he (sub_nonneg.mpr ht.top_re.2)
    (sub_nonneg.mpr ht.bottom_re.2) (sub_nonneg.mpr h1) h0 htop.2 hbot.2
  have hh : (a.im-1)*(k-a.re) + (-b.im)*(k-b.re) = k-pivot a b := by
    unfold pivot
    linarith only [congrArg (fun x => x*k) he]
  rw [hh] at hR
  constructor
  · unfold pivot
    linarith only [hL]
  · linarith only [hR]

theorem vertical_test (h : Stack K k) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hz : l • I ∈ sym K) : F K (l • I) ≤ k*l*(2-l) := by
  obtain ⟨a,b,ht⟩ := h.tips
  obtain ⟨u,v,hu,hv,he⟩ := h.pair.body.exists_F hz
  have h1 := (h.vertical_interval ht hl' hu).1
  have h2 := (h.vertical_interval ht hl' hv).2
  have h3 : v.re-u.re ≤ k*(2-l) := by linarith only [h1,h2]
  rw [← he,show det (l • I) (u-v) = l * (v.re-u.re) by simp [det]; ring]
  exact (mul_le_mul_of_nonneg_left h3 hl).trans_eq (by ring)

theorem delta_le (h : Stack K k) : delta K ≤ k := by
  let l := (gauge (sym K) I)⁻¹
  have hK := h.pair.body
  have hl : 0 < l := inv_pos.mpr (hK.sym_gauge_pos I_ne_zero)
  have hu : l • I ∈ frontier (sym K) := hK.sym_radial I_ne_zero
  have hz := hK.sym_closed.frontier_subset hu
  have hl' : l ≤ 1 := by
    obtain ⟨x,hx,y,hy,he⟩ := hz
    have hd : x.im-y.im = 2*l := by simpa using congrArg Complex.im he
    linarith only [hd,h.span x hx y hy]
  apply (hK.delta_le_F hu).trans
  apply (h.vertical_test hl.le hl' hz).trans
  linarith only [mul_nonneg h.pair.pos.le (sq_nonneg (l-1))]

end Stack

theorem Pair.delta_le (h : Pair K p q k) (hK : Square K) : delta K ≤ k := by
  obtain ⟨L,hL,hd⟩ := h.shear hK h.body.chordBound
  exact (hL.pair.body.chordBound_iff.mp hd).trans hL.delta_le

end
end Pessimal.Comparison
