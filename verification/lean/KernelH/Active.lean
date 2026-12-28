module

public import KernelH.Angles

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real Set

theorem mul_cos_le_sin {x : ℝ} (hx : 0 ≤ x) (hp : x < π/2) : x*cos x ≤ sin x := by
  rcases hx.eq_or_lt with eq|lt
  · simp [← eq]
  have h := lt_tan lt hp
  rw [tan_eq_sin_div_cos] at h
  exact ((lt_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hp⟩)).mp h).le

/-- A supporting line for sine. -/
theorem sin_tangent {a x : ℝ} (ha : 0 ≤ a) (hp : a < π/2) (hx : 0 ≤ x) :
    sin x ≤ sin a + cos a * (x-a) := by
  have h := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  have k := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hp⟩
  rcases le_total a x with le|le
  · have he := sin_add a (x-a)
    rw [add_sub_cancel] at he
    linarith [mul_le_mul_of_nonneg_left (sin_le (sub_nonneg.mpr le)) k.le,
      mul_le_mul_of_nonneg_left (cos_le_one (x-a)) h]
  have hg : (a-x)*cos a ≤ sin a :=
    (mul_le_mul_of_nonneg_right (sub_le_self a hx) k.le).trans (mul_cos_le_sin ha hp)
  have hl := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr (cos_le_one (a-x)))
  have hs := mul_le_mul_of_nonneg_left (mul_cos_le_sin (sub_nonneg.mpr le) (by linarith)) k.le
  have he := sin_sub a (a-x)
  rw [sub_sub_cancel] at he
  linarith only [he,hl,hs]

namespace Beam
/-- The only possible instantaneous slopes of the clipped credit. -/
def Active (f : Beam) (E : Vec) (k : ℝ) :=
  k = 0 ∨ k = C*sg f.g*w f.z ∧ |τ f.g f.z (f.y E)| ≤ 1/2

variable {f : Beam} {E : Vec} {k a b : ℝ}

theorem Active.size (hk : f.Active E k) (h : f.Source a b) : |k| ≤ C*w f.z := by
  rcases hk with h0|⟨eq,_⟩
  · rw [h0,abs_zero]; exact mul_nonneg C_pos.le (w_mem h.z_unit).1
  rw [eq,abs_mul,abs_mul,abs_sg,abs_of_pos C_pos,abs_of_nonneg (w_mem h.z_unit).1,mul_one]

theorem Active.uniform (hk : f.Active E k) (h : f.Source a b) : |k| ≤ 306/1000 :=
  (hk.size h).trans ((mul_le_of_le_one_right C_pos.le (w_mem h.z_unit).2).trans
    (by linarith [C_bounds.2]))

theorem Active.sign (hk : f.Active E k) (h : f.Source a b) :
    (k < 0 → f.g = false) ∧ (0 < k → f.g = true) := by
  rcases hk with h0|⟨eq,_⟩
  · simp [h0]
  have hw := mul_nonneg C_pos.le (w_mem h.z_unit).1
  cases e : f.g <;> simp [e,sg] at eq ⊢ <;> linarith

theorem Active.leverage (hk : f.Active E k) (h : f.Source a b) :
    |k * f.y E| ≤ 75/1000 := by
  rcases hk with h0|⟨eq,ht⟩
  · norm_num [h0]
  have hy : |f.y E| ≤ v*(1/2+|f.z|) := by
    have hi := abs_add_le (τ f.g f.z (f.y E)) f.z
    have h' := hi.trans (add_le_add ht le_rfl)
    rw [τ,sub_add_cancel,abs_div,abs_of_pos v_pos,abs_mul,abs_sg,one_mul] at h'
    rw [mul_comm]
    exact (div_le_iff₀ v_pos).mp h'
  have hb : w f.z*(1/2+|f.z|) ≤ 9/16 := by
    unfold w
    linarith [sq_nonneg (|f.z|-1/4)]
  rw [eq,abs_mul,abs_mul,abs_mul,abs_sg,abs_of_pos C_pos,abs_of_nonneg (w_mem h.z_unit).1,mul_one]
  calc
    _ ≤ C*w f.z*(v*(1/2+|f.z|)) :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg C_pos.le (w_mem h.z_unit).1)
    _ = C*v*(w f.z*(1/2+|f.z|)) := by ring
    _ ≤ C*v*(9/16) := mul_le_mul_of_nonneg_left hb (mul_pos C_pos v_pos).le
    _ ≤ _ := by linarith [mul_le_mul C_bounds.2.le v_bounds.2.le v_pos.le (by norm_num)]

private theorem eps_ratio (h : f.Source a b) (e : f.Fits E) :
    (46/100)*(|f.y E|/v) ≤ |f.eps E|/t ∧ |f.eps E|/t ≤ (54/100)*(|f.y E|/v) := by
  have hv := v_pos
  have ht := t_pos
  have low : (46/100)*cut*t ≤ v := by unfold cut; linarith [t_bounds.2,v_bounds.1]
  have high : v ≤ (54/100)*m*t := by
    linarith [v_bounds.2,mul_le_mul m_lo t_bounds.1.le (by norm_num) (show 0 ≤ m by linarith [m_lo])]
  obtain ⟨ha,hy⟩ := coords h e
  have he : |f.y E| = mag E*sin |f.eps E| := by
    rw [hy,abs_mul,abs_of_nonneg (mag_nonneg E)]
    have hbound := eps_bound h e
    rcases le_total 0 (f.eps E) with hl|hl
    · rw [abs_of_nonneg hl] at hbound ⊢
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hl (by linarith [t_seven,t_pos]))]
    rw [abs_of_nonpos hl] at hbound ⊢
    rw [abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hl (by linarith [t_seven,t_pos])),sin_neg]
  have lower : |f.y E| ≤ cut * |f.eps E| := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (sin_le (abs_nonneg _)) (mag_nonneg E)).trans
      (mul_le_mul_of_nonneg_right (lengths h e).2 (abs_nonneg _))
  have upper : m*|f.eps E| ≤ |f.y E| := by
    apply (mul_le_mul_of_nonneg_right (lower_bound h e) (abs_nonneg _)).trans
    rw [ha,he]
    have hc := mul_cos_le_sin (abs_nonneg (f.eps E))
      (by linarith [eps_bound h e,t_seven,t_pos])
    rw [cos_abs] at hc
    linarith only [mul_le_mul_of_nonneg_left hc (mag_nonneg E)]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right low (abs_nonneg (f.eps E)),
      mul_le_mul_of_nonneg_right lower ht.le]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right high (abs_nonneg (f.eps E)),
      mul_le_mul_of_nonneg_right upper ht.le]

theorem Active.offset (hk : f.Active E k) (h : f.Source a b) (e : f.Fits E) (hn : k ≠ 0) :
    |f.off E| ≤ 32/100 := by
  have h₀ := abs_le.mp (hk.resolve_left hn).2
  have h₁ := abs_le.mp h.z_unit
  have hr := eps_ratio h e
  have hv := v_pos
  have ht := t_pos
  rw [abs_le,off]
  unfold τ at h₀
  rcases le_total 0 (f.eps E) with hp|hp
  · have hy : 0 ≤ f.y E := by
      have he := eps_bound h e
      rw [abs_of_nonneg hp] at he
      rw [(coords h e).2]
      exact mul_nonneg (mag_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hp (by linarith [t_seven,t_pos]))
    rw [abs_of_nonneg hp,abs_of_nonneg hy] at hr
    cases eb : f.g <;> simp [eb,sg,neg_div] at h₀ hr ⊢ <;> constructor <;> linarith
  · have hy : f.y E ≤ 0 := by
      have he := eps_bound h e
      rw [abs_of_nonpos hp] at he
      rw [(coords h e).2]
      exact mul_nonpos_of_nonneg_of_nonpos (mag_nonneg _)
        (sin_nonpos_of_nonpos_of_neg_pi_le hp (by linarith [t_seven,t_pos]))
    rw [abs_of_nonpos hp,abs_of_nonpos hy] at hr
    cases eb : f.g <;> simp [eb,sg,neg_div] at h₀ hr ⊢ <;> constructor <;> linarith

end Beam
end
end Heptagon.ShortEdge
