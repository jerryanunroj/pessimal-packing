module

public import KernelH.Active

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real

/-- Weight of a slope that can work against the proposed motion. -/
private def debit (z k : ℝ) := if k < 0 then w z else 0
private theorem debit_props {z : ℝ} (k : ℝ) (h : |z| ≤ 1) :
    0 ≤ debit z k ∧ debit z k ≤ 1 ∧ debit z k+z ≤ 1 ∧ debit z k-z ≤ 1 := by
  obtain ⟨hp,hq⟩ := w_mem h
  have hl : w z+z ≤ 1 := by unfold w; linarith [le_abs_self z]
  have hr : w z-z ≤ 1 := by unfold w; linarith [neg_le_abs z]
  unfold debit
  split_ifs <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem projection_bound {z a k : ℝ} (hz : |z| ≤ 1)
    (ha : height z ≤ a) (hk : |k| ≤ C*w z) :
    m/2-26/100*debit z k ≤ a/2+k := by
  unfold debit
  split_ifs
  · have h₁ := mul_le_mul_of_nonneg_right C_bounds.2.le (w_mem hz).1
    have h₂ := mul_le_mul_of_nonneg_right η_bounds.1.le (w_mem hz).1
    linarith [(abs_le.mp hk).1,height_linear hz,(w_mem hz).1]
  · linarith [height_lower hz]

namespace Tri
variable {r : Tri} {a b c x k l n : ℝ} {i : ℤ}

/-- The label and the two adjacent clipping states give a joint
    constraint, including the exceptional label four. -/
private theorem margin (h : r.Good a b c) (q : r.Turn x i)
    (hl : r.g.Active r.Y l) (hn : r.h.Active r.Z n) :
    x+4/5*(debit r.g.z l + debit r.h.z (-n)) ≤ 4 := by
  have lab := q.label 0 0
  have form := lab.form
  have par := lab.parity
  have up := lab.upper
  simp only [Beam.pose] at form par up
  obtain ⟨u₀,u₁,u₂,u₃⟩ := debit_props l h.second.z_unit
  obtain ⟨v₀,v₁,v₂,v₃⟩ := debit_props (-n) h.third.z_unit
  have ilt : (i:ℝ) < 5 := by linarith [up,(abs_le.mp h.second.z_unit).1,(abs_le.mp h.third.z_unit).1]
  have hi : i < 5 := by exact_mod_cast ilt
  have u : r.g.g = true → debit r.g.z l = 0 := fun g => ite_eq_right (fun t => by
    have := (hl.sign h.second).1 t; simp [g] at this)
  have v : r.h.g = false → debit r.h.z (-n) = 0 := fun f => ite_eq_right (fun t => by
    have := (hn.sign h.third).2 (by linarith); simp [f] at this)
  cases g : r.g.g <;> cases f : r.h.g <;> simp [g,f] at form par
  · have : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
    linarith [v f]
  · by_cases he : i=4
    · subst i
      have endpt := q.split
      norm_num at form endpt
      have cut := (div_lt_iff₀ t_pos).mpr q.limits.2
      have hg := abs_le.mp (Beam.off_bound h.second h.snd)
      have hf := abs_le.mp (Beam.off_bound h.third h.trd)
      by_cases gl : l = 0
      · rw [show debit r.g.z l = 0 from ite_eq_right (by linarith)]
        by_cases fn : n = 0
        · rw [show debit r.h.z (-n) = 0 from ite_eq_right (by linarith)]; linarith
        · linarith [abs_le.mp (hn.offset h.third h.trd fn)]
      · have gg := abs_le.mp (hl.offset h.second h.snd gl)
        by_cases fn : n = 0
        · rw [show debit r.h.z (-n) = 0 from ite_eq_right (by linarith)]; linarith
        · linarith [abs_le.mp (hn.offset h.third h.trd fn)]
    · have : (i:ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
      linarith
  · linarith [u g,v f,show (i:ℝ) ≤ 4 by exact_mod_cast (show i ≤ 4 by omega)]
  · have : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
    linarith [u g]

private theorem vector_identity (W V E N : Vec) (k : ℝ) :
    (dot W E/2+k*dot V N)^2+(cross W E/2+k*cross V N)^2 =
      dot W W * dot E E/4+k^2*dot V V*dot N N+
        k*(dot W V*dot E N + cross W V*cross E N) := by
  unfold dot cross
  ring

private theorem remainder (h : r.Good a b c) (q : r.Turn x i)
    (hk : r.f.Active r.X k) :
    (dot (r.g.N+r.h.N) r.X/2 + k*dot (r.h.N-r.g.N) r.f.N)^2 ≤
      53/100 + 4*sin (t*x/2)^2 := by
  let s := sin (t*x/2)
  have hc : cos (t*x) = 1-2*s^2 := by
    rw [show t*x = 2*(t*x/2) by ring,cos_two_mul']
    unfold s
    linarith [sin_sq_add_cos_sq (t*x/2)]
  have hc' : dot r.g.N r.h.N = -(1-2*s^2) := q.joint.cosine.trans (congrArg Neg.neg hc)
  have hs : cross r.g.N r.h.N = sin (t*x) := q.joint.sine
  have he := vector_identity (r.g.N+r.h.N) (r.h.N-r.g.N) r.X r.f.N k
  have h₁ : dot (r.g.N+r.h.N) (r.g.N+r.h.N) = 4*s^2 := by
    simp [dot_symm r.h.N r.g.N,h.second.unit,h.third.unit,hc']; ring
  have h₂ : dot (r.h.N-r.g.N) (r.h.N-r.g.N) = 4*(1-s^2) := by
    simp [dot_symm r.h.N r.g.N,h.second.unit,h.third.unit,hc']; ring
  have h₃ : dot (r.g.N+r.h.N) (r.h.N-r.g.N) = 0 := by
    simp [dot_symm r.h.N r.g.N,h.second.unit,h.third.unit]; ring
  have h₄ : cross (r.g.N+r.h.N) (r.h.N-r.g.N) = 2*sin (t*x) := by
    simp [cross_rev r.h.N r.g.N,hs]; ring
  rw [h₁,h₂,h₃,h₄,h.first.unit,cross_rev r.X r.f.N] at he
  have hv := (hk.leverage h.first)
  unfold Beam.y at hv
  have ht := abs_le.mp (show |(k*cross r.f.N r.X)*sin (t*x)| ≤ 75/1000 by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hv)
  have hl := h.fst.short
  unfold cut at hl
  have ht₁ := mul_le_mul_of_nonneg_left hl (sq_nonneg s)
  have ht₂ := mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    ((hk.uniform h.first).trans (le_abs_self _))) (sub_nonneg.mpr
      (show s^2 ≤ 1 by simpa using sq_le_sq.mpr (show |s| ≤ |(1:ℝ)| by
        simpa using abs_sin_le_one (t*x/2))))
  change _ ≤ 53/100 + 4*s^2
  linarith only [he,ht₁,ht₂,ht.1,sq_nonneg s,
    sq_nonneg (cross (r.g.N+r.h.N) r.X/2+k*cross (r.h.N-r.g.N) r.f.N)]

private theorem tangent_bound (hx : 0 < x) : sin (t*x/2) ≤ 1/10+176/1000*x := by
  have h := sin_tangent (show 0 ≤ 3*t/2 by linarith [t_pos])
    (by linarith [t_seven,t_pos]) (show 0 ≤ t*x/2 by linarith [angle_pos hx])
  rw [show 3*t/2 = π/2-2*t by linarith [t_seven],sin_pi_div_two_sub,cos_pi_div_two_sub,
    cos_two_mul,sin_two_mul] at h
  rw [show π/2-2*t = 3*t/2 by linarith [t_seven]] at h
  change _ ≤ 2*u^2-1+2*v*u*(t*x/2-3*t/2) at h
  have hu : 175/1000 ≤ t*v*u ∧ t*v*u ≤ 176/1000 := by
    have h₀ := mul_le_mul t_bounds.1.le v_bounds.1.le (by norm_num) t_pos.le
    have h₁ := mul_le_mul t_bounds.2.le v_bounds.2.le v_pos.le (by norm_num)
    constructor
    · linarith [mul_le_mul h₀ u_bounds.1.le (by norm_num) (mul_pos t_pos v_pos).le]
    · linarith [mul_le_mul h₁ u_bounds.2.le u_pos.le (by norm_num)]
  linarith only [h,u2_bounds.2,hu.1,mul_le_mul_of_nonneg_right hu.2 hx.le]

/-- Magnitude of the first-order decrease along a gap motion. -/
def descent (r : Tri) (k l n : ℝ) :=
  (r.g.a r.Y+r.h.a r.Z)/2+l-n+dot (r.g.N+r.h.N) r.X/2+
    k*dot (r.h.N-r.g.N) r.f.N

theorem positive_descent (h : r.Good a b c) (q : r.Turn x i)
    (hk : r.f.Active r.X k) (hl : r.g.Active r.Y l) (hn : r.h.Active r.Z n) :
    0 < r.descent k l n := by
  let S := debit r.g.z l + debit r.h.z (-n)
  let R := dot (r.g.N+r.h.N) r.X/2+k*dot (r.h.N-r.g.N) r.f.N
  have hS : 0 ≤ S ∧ S ≤ 2 := by
    unfold S
    have hg := debit_props l h.second.z_unit
    have hh := debit_props (-n) h.third.z_unit
    constructor <;> linarith
  have hs : 0 ≤ sin (t*x/2) := by
    have h₁ : 0 < x := q.joint.positive
    have h₂ : x < 7 := q.joint.upper
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_pos h₁]) (by linarith [angle_lt h₂,pi_pos])
  have hs' : sin (t*x/2) ≤ 804/1000-1408/10000*S := by
    unfold S
    linarith [margin h q hl hn,tangent_bound (show 0 < x from q.joint.positive)]
  have hr : R^2 < (18/10-26/100*S)^2 := by
    unfold R
    linarith only [remainder h q hk,pow_le_pow_left₀ hs hs' 2,hS.2,pow_le_pow_left₀ hS.1 hS.2 2]
  have hneg := (abs_lt.mp ((sq_lt_sq.mp hr).trans_eq
    (abs_of_pos (show 0 < 18/10-26/100*S by linarith)))).1
  unfold S R at hneg
  have hl' := projection_bound h.second.z_unit h.snd.normal (hl.size h.second)
  have hn' := projection_bound h.third.z_unit h.trd.normal
    (show |-n| ≤ C*w r.h.z by rw [abs_neg]; exact hn.size h.third)
  unfold descent
  linarith only [hl',hn',hneg,m_lo]

end Tri
end
end Heptagon.ShortEdge
