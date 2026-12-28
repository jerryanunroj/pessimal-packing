module

public import KernelH.Minimum

@[expose] public section

/- A low-score triangle cannot have two sides as long as 2.06.
   This slightly strengthens the boundary exclusion at 2.09 and keeps
   the angles between consecutive normals strictly away from zero
   throughout the minimization. -/
namespace Heptagon.ShortEdge
noncomputable section
open Real

def large : ℝ := 103/50

theorem closed_dot {X Y Z : Vec} (h : X+Y+Z=0) :
    mag X^2 = mag Y^2+mag Z^2+2*dot Y Z := by
  have e : X = -(Y+Z) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,h])
  rw [mag_sq,mag_sq,mag_sq,e]
  simp only [dot_neg,neg_dot,dot_add,add_dot,dot_symm Z Y]
  ring

theorem closed_heron {X Y Z : Vec} (h : X+Y+Z=0) :
    heron (mag X^2) (mag Y^2) (mag Z^2) = 16*(cross X Y/2)^2 := by
  rw [heron,closed_dot h,← cyclic_cross _ _ _ h,mag_sq,mag_sq]
  linarith only [square_expand Y Z]

private theorem acute_pair {X Y Z : Vec} (h : X+Y+Z=0)
    (x : m ≤ mag X ∧ mag X ≤ cut) (y : m ≤ mag Y ∧ mag Y ≤ cut)
    (z : m ≤ mag Z ∧ mag Z ≤ cut) : dot Y Z < 0 ∧ -μ < dot Y Z := by
  have hlo : 0 ≤ m := by linarith [m_lo]
  have hxl := m_sq.trans (pow_le_pow_left₀ hlo x.1 2)
  have hyl := m_sq.trans (pow_le_pow_left₀ hlo y.1 2)
  have hzl := m_sq.trans (pow_le_pow_left₀ hlo z.1 2)
  have hxu := pow_le_pow_left₀ (mag_nonneg _) x.2 2
  have hyu := pow_le_pow_left₀ (mag_nonneg _) y.2 2
  have hzu := pow_le_pow_left₀ (mag_nonneg _) z.2 2
  unfold μ cut at *
  constructor <;> linarith [closed_dot h]

private theorem heron_inc {a b x y : ℝ} (ha : a ≤ b) (hu : b ≤ x+y) :
    heron a x y ≤ heron b x y := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2*(x+y)-a-b by linarith)
  unfold heron
  linarith only [h]

private theorem cycle_H (x y z : ℝ) : heron x y z = heron y z x := by unfold heron; ring

private theorem reduction {x y z : ℝ} (hx : μ ≤ x ∧ x ≤ cut^2)
    (hy : large^2 ≤ y ∧ y ≤ cut^2) (hz : large^2 ≤ z ∧ z ≤ cut^2) :
    heron (clamp x) (large^2) (large^2) ≤ heron x y z := by
  have hxl := hx.1
  have hxu := hx.2
  unfold μ at hxl
  unfold cut at hxu
  unfold large cut at hy hz
  have a : x ≤ large^2+large^2 := by unfold large; linarith
  have b : y ≤ large^2+x := by unfold large; linarith
  have c : z ≤ x+y := by linarith
  apply (heron_inc (clamp_le x) a).trans
  rw [cycle_H x]
  apply (heron_inc hy.1 b).trans
  rw [cycle_H y,← cycle_H z]
  exact heron_inc hz.1 c

theorem pair_big_area {x y z K : ℝ} (hK : 0 ≤ K)
    (area : heron (x^2) (y^2) (z^2) = 16*K^2) (hx : m ≤ x ∧ x ≤ cut)
    (hy : large ≤ y ∧ y ≤ cut) (hz : large ≤ z ∧ z ≤ cut) :
    top + cap x + 2*(17/250) < K := by
  have hp : 0 ≤ m := by linarith [m_lo]
  have hq : 0 ≤ large := by norm_num [large]
  have hxl := m_sq.trans (pow_le_pow_left₀ hp hx.1 2)
  have hxu := pow_le_pow_left₀ (hp.trans hx.1) hx.2 2
  have hlow := reduction ⟨hxl,hxu⟩
    ⟨pow_le_pow_left₀ hq hy.1 2,pow_le_pow_left₀ (hq.trans hy.1) hy.2 2⟩
    ⟨pow_le_pow_left₀ hq hz.1 2,pow_le_pow_left₀ (hq.trans hz.1) hz.2 2⟩
  have hend (v : ℝ) (hv : μ ≤ v ∧ v ≤ ν) :
      16*(top+penalty v+2*(17/250))^2 < heron v (large^2) (large^2) := by
    have hh := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)
    unfold top penalty large heron
    unfold ν at *
    unfold μ at *
    linarith
  have hb := (hend _ (clamp_mem hxl)).trans_le (hlow.trans_eq area)
  by_contra! hn
  have he : K ≤ top+penalty (clamp (x^2))+2*(17/250) := by linarith [cap_penalty x]
  linarith [pow_le_pow_left₀ hK he 2]

private theorem lower_cos : 6234/10000 ≤ cos (2*t) := by
  rw [cos_two_mul,show cos t = u from rfl]
  linarith [u2_bounds.1]

theorem upper_cos : cos (276/100*t) ≤ 327/1000 := by
  let x := π/2-276/100*t
  have hl : 332/1000 ≤ x := by unfold x; linarith [t_seven,t_bounds.1]
  have hu : x ≤ 3322/10000 := by unfold x; linarith [t_seven,t_bounds.2]
  have hp : 0 ≤ x := by linarith
  have h := sin_bound (show |x| ≤ 1 by rw [abs_of_nonneg hp]; linarith)
  rw [abs_of_nonneg hp] at h
  rw [← sin_pi_div_two_sub]
  change sin x ≤ _
  linarith [(abs_le.mp h).2,pow_le_pow_left₀ (by norm_num) hl 3,pow_le_pow_left₀ hp hu 5]

private theorem lower_large {x y z : ℝ} (hx : μ ≤ x^2) (hy : m ≤ y ∧ y ≤ large)
    (hz : m ≤ z ∧ z ≤ cut) :
    y^2+z^2-2*y*z*(6234/10000) < x^2 := by
  have hp := m_lo.trans hy.1
  have hq := m_lo.trans hz.1
  have uy := hy.2
  have uz := hz.2
  unfold large at uy
  unfold cut at uz
  have ha := mul_nonneg (sub_nonneg.mpr uy) (show 0 ≤ 103/50+y-2*z*(6234/10000) by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr uz) (show 0 ≤ 209/100+z-2*(103/50)*(6234/10000) by linarith)
  unfold μ at hx
  linarith

namespace Tri
variable {r : Tri} {a b c : ℝ}

theorem Good.acute (h : r.Good a b c) : dot r.Y r.Z < 0 :=
  (acute_pair h.closed (Beam.lengths h.first h.fst) (Beam.lengths h.second h.snd)
    (Beam.lengths h.third h.trd)).1

theorem Good.pos (h : r.Good a b c) : 0 < cross r.X r.Y := by
  have hx := Beam.lengths h.first h.fst
  have hy := Beam.lengths h.second h.snd
  have hz := Beam.lengths h.third h.trd
  have hm : 0 ≤ m := by linarith [m_lo]
  have hp : 0 ≤ μ := by norm_num [μ]
  have lo := m_sq.trans (pow_le_pow_left₀ hm hy.1 2)
  have hi := m_sq.trans (pow_le_pow_left₀ hm hz.1 2)
  rw [mag_sq] at lo hi
  have hd := acute_pair h.closed hx hy hz
  have hl : |dot r.Y r.Z| < μ := by rw [abs_lt]; exact ⟨hd.2,hd.1.trans_le hp⟩
  have hq := (sq_lt_sq₀ (abs_nonneg _) hp).mpr hl
  rw [sq_abs] at hq
  by_contra! hn
  have he := (cyclic_cross _ _ _ h.closed).trans (le_antisymm hn h.direct)
  have hs := square_expand r.Y r.Z
  rw [he] at hs
  linarith [mul_le_mul lo hi hp (hp.trans lo)]

theorem Minimum.excludes (h : r.Minimum a b c) : mag r.Y < large ∨ mag r.Z < large := by
  by_contra! big
  have hs := pair_big_area (half_pos h.pos).le (closed_heron h.closed) (Beam.lengths h.first h.fst)
    ⟨big.1,(Beam.lengths h.second h.snd).2⟩ ⟨big.2,(Beam.lengths h.third h.trd).2⟩
  have h₀ := (abs_le.mp (Beam.cap_bound h.first h.fst)).1
  have h₁ := (abs_le.mp ((Beam.cap_bound h.second h.snd).trans (min_le_left _ _))).1
  have h₂ := (abs_le.mp ((Beam.cap_bound h.third h.trd).trans (min_le_left _ _))).1
  have low := h.low
  unfold score at low
  linarith [top_gt]

/-- One shorter incident side suffices for the stronger lower bound.
    This applies in particular whenever all three pairs touch. -/
theorem Good.angle_limits_of_small (h : r.Good a b c)
    (ex : mag r.Y < large ∨ mag r.Z < large) {θ : ℝ}
    (ht : 0 ≤ θ ∧ θ ≤ π) (law : dot r.Y r.Z = -(mag r.Y*mag r.Z*cos θ)) :
    2*t < θ ∧ θ < 276/100*t := by
  have hx := Beam.lengths h.first h.fst
  have hy := Beam.lengths h.second h.snd
  have hz := Beam.lengths h.third h.trd
  have hm : 0 ≤ m := by linarith [m_lo]
  have hl := m_sq.trans (pow_le_pow_left₀ hm hx.1 2)
  have hu := pow_le_pow_left₀ (mag_nonneg _) hx.2 2
  have hp := mul_nonneg (mag_nonneg r.Y) (mag_nonneg r.Z)
  have hh := closed_dot h.closed
  constructor
  · by_contra! hn
    have e := lower_cos.trans (cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [t_seven,t_pos]) hn)
    have l := mul_le_mul_of_nonneg_left e hp
    rcases ex with big|big
    · linarith only [l,hh,law,lower_large hl ⟨hy.1,big.le⟩ hz]
    linarith only [l,hh,law,lower_large hl ⟨hz.1,big.le⟩ hy]
  · by_contra! hn
    have e := (cos_le_cos_of_nonneg_of_le_pi (by linarith [t_pos]) ht.2 hn).trans upper_cos
    have u := mul_le_mul_of_nonneg_left e hp
    have l := m_sq.trans (show m^2 ≤ mag r.Y*mag r.Z by
      rw [sq]; exact mul_le_mul hy.1 hz.1 hm (mag_nonneg _))
    unfold μ at l
    unfold cut at hu
    linarith only [u,hh,law,l,hu,sq_nonneg (mag r.Y-mag r.Z)]

theorem Minimum.angle_limits (h : r.Minimum a b c) {θ : ℝ}
    (ht : 0 ≤ θ ∧ θ ≤ π) (law : dot r.Y r.Z = -(mag r.Y*mag r.Z*cos θ)) :
    2*t < θ ∧ θ < 276/100*t :=
  h.toGood.angle_limits_of_small h.excludes ht law

end Tri
end
end Heptagon.ShortEdge
