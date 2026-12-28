module

public import Heptagon.Polygon

@[expose] public section

namespace Heptagon
noncomputable section
open Real

theorem cos_unit {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) : 1/10 < cos x := by
  have h := sq_le_sq' hx.1 hx.2
  linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]

private theorem contact_limits {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ t) (hq : 0 ≤ q) (hq' : q ≤ 2*t) :
    -(v*cos (p-q/2)) ≤ (u+cos (t-q))*sin (p-q/2) - cos (p-q/2)*sin (t-q) ∧
    (u+cos (t-q))*sin (p-q/2) - cos (p-q/2)*sin (t-q) ≤ v*cos (p-q/2) := by
  let A := p-q/2
  have h₀ : 0 ≤ sin (A+t) + sin (A-(t-q)) := by
    have hl := Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [t_seven,t_pos])
    have hu := cos_unit (show -1 ≤ t-q/2 ∧ t-q/2 ≤ 1 by
      constructor <;> linarith [t_bounds.2])
    rw [show A+t = p+(t-q/2) by unfold A; ring,show A-(t-q) = p-(t-q/2) by unfold A; ring,
      Real.sin_add p (t-q/2),Real.sin_sub p (t-q/2)]
    linarith [mul_nonneg hl (show 0 ≤ cos (t-q/2) by linarith)]
  have h₁ : sin (A-t) + sin (A-(t-q)) ≤ 0 := by
    have hl := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t-p)
      (by linarith [t_seven,t_pos])
    rw [show t-p = -(p-t) by ring,Real.sin_neg] at hl
    have hu := cos_unit (show -1 ≤ q/2 ∧ q/2 ≤ 1 by constructor <;> linarith [t_bounds.2])
    rw [show A-t = p-t-q/2 by unfold A; ring,show A-(t-q) = (p-t)+q/2 by unfold A; ring,
      Real.sin_sub,Real.sin_add]
    linarith [mul_nonpos_of_nonpos_of_nonneg (show sin (p-t) ≤ 0 by linarith)
      (show 0 ≤ cos (q/2) by linarith)]
  rw [Real.sin_add A t,Real.sin_sub A (t-q)] at h₀
  rw [Real.sin_sub A t,Real.sin_sub A (t-q)] at h₁
  unfold A at h₀ h₁
  unfold u v
  constructor <;> linarith

/-- If the center displacement were too short, choose r < 1 so that
    the two normal components agree. The two sine inequalities put the
    remaining component in the scaled facet. Both points are interior. -/
theorem support_pos {p q l : ℝ} (h : Apart l (p-q/2) (p+q/2))
    (hp : 0 ≤ p) (hp' : p ≤ t) (hq : 0 ≤ q) (hq' : q ≤ 2*t) :
    u+cos (t-q) ≤ l*cos (p-q/2) := by
  by_contra! fail
  let A := p-q/2
  let H := u+cos (t-q)
  let r := l*cos A / H
  let Y := l*sin A-r*sin (t-q)
  have hl := h.len
  have hA : 0 ≤ cos A := by
    have e := cos_unit (show -1 ≤ A ∧ A ≤ 1 by unfold A; constructor <;> linarith [t_bounds.2])
    linarith
  have hH : 0 < H := by
    have e := cos_unit (show -1 ≤ t-q ∧ t-q ≤ 1 by constructor <;> linarith [t_bounds.2])
    unfold H
    linarith [u_pos]
  have r0 : 0 ≤ r := div_nonneg (mul_nonneg hl hA) hH.le
  have r1 : r < 1 := (div_lt_one hH).mpr fail
  have prod : r*H = l*cos A := div_mul_cancel₀ _ hH.ne'
  have ey : Y*H = l*(H*sin A-cos A*sin (t-q)) := by
    unfold Y
    linarith [congrArg (fun k : ℝ => k*sin (t-q)) prod]
  have ev : r*v*H = l*(v*cos A) := by linarith [congrArg (fun k : ℝ => k*v) prod]
  obtain ⟨hlo,hhi⟩ := contact_limits hp hp' hq hq'
  have yr : |Y| ≤ r*v := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ hH
    · rw [neg_mul,ev,ey]
      have he := mul_le_mul_of_nonneg_left hlo hl
      rw [mul_neg] at he
      exact he
    · rw [ev,ey]
      exact mul_le_mul_of_nonneg_left hhi hl
  apply h.normal_frame (scaled_side r0 r1 yr)
  change Inside (p+q/2-A) (l*cos A-r*u) (l*sin A-Y)
  rw [show p+q/2-A=q by unfold A; ring,show l*cos A-r*u=r*cos (t-q) by unfold H at prod; linarith,
    show l*sin A-Y=r*sin (t-q) by unfold Y; ring]
  exact scaled_vertex r0 r1 q

theorem support_q {p q l : ℝ} (h : Apart l (p-q/2) (p+q/2))
    (hp : |p| ≤ t) (hq : 0 ≤ q) (hq' : q ≤ 2*t) :
    u+cos (t-q) ≤ l*cos (|p|-q/2) := by
  rcases le_total 0 p with e|e
  · rw [abs_of_nonneg e] at hp ⊢
    exact support_pos h e hp hq hq'
  · rw [abs_of_nonpos e] at hp ⊢
    have h' := h.reflect.swap
    rw [show -(p+q/2) = -p-q/2 by ring,show -(p-q/2) = -p+q/2 by ring] at h'
    exact support_pos h' (neg_nonneg.mpr e) hp hq hq'

theorem support {p q l : ℝ} (h : Apart l (p-q/2) (p+q/2))
    (hp : |p| ≤ t) (hq : |q| ≤ 2*t) :
    u+cos (t-|q|) ≤ l*cos (|p|-|q|/2) := by
  rcases le_total 0 q with e|e
  · rw [abs_of_nonneg e] at hq ⊢
    exact support_q h hp e hq
  · rw [abs_of_nonpos e] at hq ⊢
    have h' : Apart l (p-(-q)/2) (p+(-q)/2) := by
      rw [show p-(-q)/2=p+q/2 by ring,show p+(-q)/2=p-q/2 by ring]
      exact h.swap
    exact support_q h' hp (neg_nonneg.mpr e) hq

end
end Heptagon
