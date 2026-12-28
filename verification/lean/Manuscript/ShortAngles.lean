module

public import KernelH.Acute
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/- The angular bounds for every short triangle, before minimization. -/
namespace Pessimal.Manuscript
noncomputable section
open Heptagon Real

theorem arcsin_lower : 198/100*t < 2*arcsin (m/(2*cut)) := by
  let x := 99/100*t
  have hx : 444/1000 ≤ x := by unfold x; linarith [t_bounds.1]
  have hy : x ≤ 4444/10000 := by unfold x; linarith [t_bounds.2]
  have hp : 0 ≤ x := by linarith
  have hs := sin_bound (show |x| ≤ 1 by rw [abs_of_nonneg hp]; linarith)
  rw [abs_of_nonneg hp] at hs
  have h₀ : sin x < 431/1000 := by
    linarith [(abs_le.mp hs).2,pow_le_pow_left₀ (by norm_num) hx 3,pow_le_pow_left₀ hp hy 5]
  have h₁ : sin x < m/(2*cut) := by
    rw [cut,lt_div_iff₀ (by norm_num : (0:ℝ) < 2*(209/100)),m]
    linarith only [u_bounds.1,h₀]
  have h₂ : m/(2*cut) ≤ 1 := by
    rw [cut,div_le_iff₀ (by norm_num : (0:ℝ) < 2*(209/100)),m]
    linarith only [u_bounds.2]
  have e := arcsin_lt_arcsin (neg_one_le_sin x) h₁ h₂
  rw [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_three])] at e
  unfold x at e
  linarith only [e]

theorem arcsin_upper : 2*arcsin (cut/(2*m)) < 276/100*t := by
  let x := 138/100*t
  have hx : 0 < x := by unfold x; linarith [t_pos]
  have hy : x < π/2 := by unfold x; linarith [t_seven,t_pos]
  have h := Heptagon.ShortEdge.upper_cos
  rw [show (276:ℝ)/100*t = 2*x by unfold x; ring,cos_two_mul] at h
  have hp := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hl : 58/100 < sin x := by
    apply (sq_lt_sq₀ (by norm_num) hp.le).mp
    rw [sin_sq]
    linarith only [h]
  have hm : 0 < 2*m := by linarith [m_lo]
  have hh : cut/(2*m) < 58/100 := by
    rw [div_lt_iff₀ hm,cut,m]
    linarith only [u_bounds.1]
  have hu : -1 ≤ cut/(2*m) := by rw [le_div_iff₀ hm,cut]; linarith
  have e := arcsin_lt_arcsin hu (hh.trans hl) (sin_le_one x)
  rw [arcsin_sin (by linarith [pi_pos]) hy.le] at e
  unfold x at e
  linarith only [e]

/-- The half-angle formula compares both ends of the range without
taking derivatives or assuming that any particular pair touches. -/
theorem short_range {L a b θ : ℝ} (hL : m ≤ L ∧ L ≤ cut)
    (ha : m ≤ a ∧ a ≤ cut) (hb : m ≤ b ∧ b ≤ cut) (ht : θ ∈ Set.Icc (0:ℝ) π)
    (law : L^2 = a^2 + b^2 - 2*a*b*cos θ) :
    198/100*t < 2*arcsin (m/(2*cut)) ∧ 2*arcsin (m/(2*cut)) ≤ θ ∧
    θ ≤ 2*arcsin (cut/(2*m)) ∧ 2*arcsin (cut/(2*m)) < 276/100*t := by
  let s := sin (θ/2)
  have hs : 0 ≤ s := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2,pi_pos])
  have he : 4*a*b*s^2 = L^2 - (a-b)^2 := by
    have e : cos θ = 2*cos (θ/2)^2-1 := by rw [← cos_two_mul]; ring_nf
    unfold s
    rw [law,e,sin_sq]
    ring
  have hm : 0 < m := by linarith [m_lo]
  have hc : 0 < cut := by norm_num [cut]
  have ap := hm.trans_le ha.1
  have bp := hm.trans_le hb.1
  have hd : cut*|a-b| ≤ cut^2 - a*b := by
    rcases le_total b a with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (add_nonneg hc.le bp.le)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mul_nonneg (sub_nonneg.mpr hb.2) (add_nonneg hc.le ap.le)]
  have hu : cut*|a-b| ≤ m^2 := by
    have h : |a-b| ≤ cut - m := abs_le.mpr ⟨by linarith,by linarith⟩
    apply (mul_le_mul_of_nonneg_left h hc.le).trans
    unfold cut
    linarith [m_lo,m_sq,show μ = 32469/10000 by rfl]
  have hd' : cut^2*(a-b)^2 ≤ (cut^2-a*b)*m^2 := by
    rw [← sq_abs (a-b),← mul_pow,pow_two]
    exact mul_le_mul hd hu (by positivity) ((by positivity : 0 ≤ cut*|a-b|).trans hd)
  have lo : m/(2*cut) ≤ s := by
    rw [div_le_iff₀ (by positivity : 0 < 2*cut)]
    apply (sq_le_sq₀ hm.le (by positivity)).mp
    apply (mul_le_mul_iff_right₀ (mul_pos ap bp)).mp
    linarith only [hd',congrArg (fun x => cut^2*x) he,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hL.1 2) (sq_nonneg cut)]
  have hi : s ≤ cut/(2*m) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*m)]
    apply (sq_le_sq₀ (by positivity) hc.le).mp
    have h := mul_le_mul ha.1 hb.1 hm.le ap.le
    linarith only [he,sq_nonneg (a-b),pow_le_pow_left₀ (hm.le.trans hL.1) hL.2 2,
      mul_le_mul_of_nonneg_right h (sq_nonneg s)]
  have eq : arcsin s = θ/2 := arcsin_sin (by linarith [ht.1,pi_pos]) (by linarith [ht.2])
  exact ⟨arcsin_lower,by linarith only [eq,arcsin_le_arcsin lo],
    by linarith only [eq,arcsin_le_arcsin hi],arcsin_upper⟩

end
end Pessimal.Manuscript
