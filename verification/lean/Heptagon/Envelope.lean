module

public import Heptagon.Edge

@[expose] public section

namespace Heptagon
noncomputable section

/- Use a rational lower bound for the squared minimum distance. This
   increases the allowable penalties and leaves a strict surplus. -/
def μ : ℝ := 32469/10000
def ν : ℝ := μ + 68/165
def cut : ℝ := 209/100
def long : ℝ := 29/10
def far : ℝ := 159/50
def toll : ℝ := 1/4
def top : ℝ := 15327/10000

theorem m_sq : μ ≤ m^2 := by
  unfold μ m
  linarith [u2_bounds.1]

theorem m_lo : 9/5 ≤ m := by unfold m; linarith [u_bounds.1]
theorem top_gt : critical < top := critical_rough.2

def heron (x y z : ℝ) := 4*y*z-(y+z-x)^2
def penalty (y : ℝ) := 33/200*(y-μ)
def clamp (y : ℝ) := min y ν
def boxTest (g h k x y z : ℝ) :=
  g*y*z-h*(y+z-x)^2-16*(k+penalty y+penalty z)^2

private theorem interpolate {a b x l r y w : ℝ}
    (h0 : a < b) (hl : a ≤ x) (hu : x ≤ b)
    (h1 : 0 < l) (h2 : 0 < r) (hw : 0 ≤ w)
    (e : (b-a)*y = (b-x)*l + (x-a)*r + w*(b-a)*(x-a)*(b-x)) :
    0 < y := by
  have m1 := sub_nonneg.mpr hl
  have m2 := sub_nonneg.mpr hu
  have m3 := sub_pos.mpr h0
  have hh : 0 < (b-x)*l + (x-a)*r := by
    rcases hl.eq_or_lt with eq|lt
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg m1 h2.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg m2 h1.le) (mul_pos (sub_pos.mpr lt) h2)
  have he := add_pos_of_pos_of_nonneg hh
    (mul_nonneg (mul_nonneg (mul_nonneg hw m3.le) m1) m2)
  rw [← e] at he
  exact pos_of_mul_pos_right he m3.le

private theorem expand_y {g h k x y z : ℝ} (h0 : 0 ≤ h) (hy : μ ≤ y ∧ y ≤ ν)
    (hl : 0 < boxTest g h k x μ z) (hu : 0 < boxTest g h k x ν z) :
    0 < boxTest g h k x y z := by
  refine interpolate (by norm_num [ν,μ]) hy.1 hy.2 hl hu
    (by positivity : 0 ≤ h+16*(33/200)^2) ?_
  unfold boxTest penalty
  ring

private theorem expand_z {g h k x y z : ℝ} (h0 : 0 ≤ h) (hz : μ ≤ z ∧ z ≤ ν)
    (hl : 0 < boxTest g h k x y μ) (hu : 0 < boxTest g h k x y ν) :
    0 < boxTest g h k x y z := by
  refine interpolate (by norm_num [ν,μ]) hz.1 hz.2 hl hu
    (by positivity : 0 ≤ h+16*(33/200)^2) ?_
  unfold boxTest penalty
  ring

private theorem expand_x {g h k x y z l r : ℝ} (h0 : 0 ≤ h) (h1 : l < r)
    (hx : l ≤ x ∧ x ≤ r) (hl : 0 < boxTest g h k l y z) (hu : 0 < boxTest g h k r y z) :
    0 < boxTest g h k x y z := by
  refine interpolate h1 hx.1 hx.2 hl hu h0 ?_
  unfold boxTest penalty
  ring

theorem first_box {x y z : ℝ} (hx : cut^2 ≤ x ∧ x ≤ long^2)
    (hy : μ ≤ y ∧ y ≤ ν) (hz : μ ≤ z ∧ z ≤ ν) :
    0 < boxTest 4 1 top x y z := by
  apply expand_x (by norm_num) (by norm_num [cut,long]) hx
  all_goals apply expand_y (by norm_num) hy
  all_goals apply expand_z (by norm_num) hz
  all_goals norm_num [boxTest,penalty,cut,long,top,ν,μ]

theorem second_box {x y z : ℝ} (hx : long^2 ≤ x ∧ x ≤ far^2)
    (hy : μ ≤ y ∧ y ≤ ν) (hz : μ ≤ z ∧ z ≤ ν) :
    0 < boxTest 4 1 (top-toll) x y z := by
  apply expand_x (by norm_num) (by norm_num [long,far]) hx
  all_goals apply expand_y (by norm_num) hy
  all_goals apply expand_z (by norm_num) hz
  all_goals norm_num [boxTest,penalty,long,far,top,toll,ν,μ]

theorem third_box {y z : ℝ} (hy : μ ≤ y ∧ y ≤ ν) (hz : μ ≤ z ∧ z ≤ ν) :
    0 < boxTest (far^2/4) 0 (top-toll) 0 y z := by
  apply expand_y (by norm_num) hy
  all_goals apply expand_z (by norm_num) hz
  all_goals norm_num [boxTest,penalty,far,top,toll,ν,μ]

theorem clamp_le (y : ℝ) : clamp y ≤ y := min_le_left _ _
theorem clamp_mem {y : ℝ} (hy : μ ≤ y) : μ ≤ clamp y ∧ clamp y ≤ ν :=
  ⟨le_min hy (by norm_num [μ,ν]),min_le_right _ _⟩

theorem cap_penalty (s : ℝ) : cap s ≤ penalty (clamp (s^2)) := by
  rcases le_total (s^2) ν with h|h
  · rw [clamp,min_eq_left h]
    apply le_trans (min_le_right _ _)
    unfold penalty
    linarith [m_sq]
  · rw [clamp,min_eq_right h]
    apply le_trans (min_le_left _ _)
    norm_num [penalty,ν,μ]

theorem heron_mid {x y z v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hy : v ≤ y) (hz : w ≤ z)
    (hyu : y ≤ x) (hzu : z ≤ x) : heron x v w ≤ heron x y z := by
  have hv' := hv.trans hy
  have hw' := hw.trans hz
  have ev := mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ 2*(x+w)-v-y)
  have ew := mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ 2*(x+y)-w-z)
  unfold heron
  linarith

private theorem box_lower {g h k x y z K : ℝ}
    (hK : 0 ≤ K) (hr : g*clamp y*clamp z - h*(clamp y+clamp z-x)^2 ≤ 16*K^2)
    (ht : 0 < boxTest g h k x (clamp y) (clamp z)) :
    k + penalty (clamp y) + penalty (clamp z) < K := by
  unfold boxTest at ht
  by_contra! hn
  linarith [pow_le_pow_left₀ hK hn 2]

theorem medium_area {x y z k K : ℝ}
    (hK : 0 ≤ K) (he : heron x (y^2) (z^2) = 16*K^2)
    (hy : μ ≤ y^2 ∧ y^2 ≤ x) (hz : μ ≤ z^2 ∧ z^2 ≤ x)
    (ht : 0 < boxTest 4 1 k x (clamp (y^2)) (clamp (z^2))) :
    k + cap y + cap z < K := by
  have hl : 0 ≤ μ := by norm_num [μ]
  have h := heron_mid (hl.trans (clamp_mem hy.1).1) (hl.trans (clamp_mem hz.1).1)
    (clamp_le _) (clamp_le _) hy.2 hz.2
  have hb := box_lower hK (by rw [one_mul]; exact h.trans_eq he) ht
  linarith [cap_penalty y, cap_penalty z]

theorem far_area {y z K : ℝ} (hK : 0 ≤ K) (hy : μ ≤ y^2) (hz : μ ≤ z^2)
    (he : far*y*z ≤ 8*K) (hy' : 0 ≤ y) (hz' : 0 ≤ z) :
    top-toll + cap y + cap z < K := by
  have hf : 0 ≤ far := by norm_num [far]
  have hl : 0 ≤ μ := by norm_num [μ]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  have hc := mul_le_mul (clamp_le (y^2)) (clamp_le (z^2))
    (hl.trans (clamp_mem hz).1) (sq_nonneg y)
  have h := mul_le_mul_of_nonneg_left hc (sq_nonneg far)
  have ht := third_box (clamp_mem hy) (clamp_mem hz)
  have hb := box_lower hK (by linarith) ht
  linarith [cap_penalty y,cap_penalty z]

end
end Heptagon
