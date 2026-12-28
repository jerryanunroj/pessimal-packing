module

public import KernelH.Slopes

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section

theorem height_linear {z : ℝ} (hz : |z| ≤ 1) : m+η*w z ≤ height z := by
  rw [height_eq]
  obtain ⟨h,k,_⟩ := H_bounds (w_mem hz)
  exact h.trans k

theorem height_lower {z : ℝ} (hz : |z| ≤ 1) : m ≤ height z := by
  have e : 0 ≤ η := by linarith [η_bounds.1]
  exact (le_add_of_nonneg_right (mul_nonneg e (w_mem hz).1)).trans (height_linear hz)

theorem height_quad {z : ℝ} (hz : |z| ≤ 1) :
    m+β/2*(1-|z|^2) ≤ height z := by
  rw [height_eq]
  apply le_trans _ (H_bounds (w_mem hz)).2.1
  have he : 0 ≤ η-β/2 := by linarith [η_bounds.1,β_bounds.2]
  unfold H w
  linarith only [mul_nonneg he (sq_nonneg (1-|z|))]

theorem clip_le (x : ℝ) : |clip x| ≤ min |x| (1/2) := by
  refine le_min ?_ (clip_bounds x)
  unfold clip
  rw [abs_le]
  refine ⟨le_trans ?_ (le_max_right _ _),max_le ?_ ((min_le_left _ _).trans (le_abs_self _))⟩
  · exact le_min (by linarith [neg_le_abs x]) (by linarith [abs_nonneg x])
  · linarith [abs_nonneg x]

private theorem loss0 {b x : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1-b)*(min x (1/2)+b/4) ≤ 1/2 := by
  have h := mul_le_mul_of_nonneg_left (min_le_right x (1/2)) (sub_nonneg.mpr hb')
  linarith [sq_nonneg b]

private theorem loss1 {b x : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1-b)*(min x (1/2)+b/4) ≤ 437/1000*(1-b^2)+11/1000*(1-b^2)^2+234/1000*(x-b)^2 := by
  have h := sub_nonneg.mpr hb'
  rcases le_total (1/2) b with hi|lo
  · have k := mul_le_mul_of_nonneg_left (min_le_right x (1/2)) h
    have e := mul_nonneg h (by linarith : 0 ≤ 437/1000*(1+b)-(1/2+b/4))
    linarith only [k,e,sq_nonneg (1-b^2),sq_nonneg (x-b)]
  have hq : 3/4 ≤ 1-b^2 := by linarith [pow_le_pow_left₀ hb lo 2]
  have k := mul_nonneg (by linarith : 0 ≤ 1-b^2) (by linarith : 0 ≤ 11/1000*(1-b^2)-8/1000)
  have q : (1-b)*(min x (1/2)+b/4) ≤ 445/1000*(1-b^2)+234/1000*(x-b)^2 := by
    rcases le_total x (1/2) with left|right
    · rw [min_eq_left left]
      have t := mul_nonneg (sub_nonneg.mpr left) (by linarith :
        0 ≤ 1-b-234/1000*(1/2+x-2*b))
      linarith only [t,hb,sq_nonneg b]
    rw [min_eq_right right]
    have e := pow_le_pow_left₀ (sub_nonneg.mpr lo) (sub_le_sub_right right b) 2
    linarith only [e,hb,sq_nonneg b]
  linarith only [k,q]

private theorem coef :
    C*(437/1000) ≤ (33/200)*m*t ∧
    C*(11/1000) ≤ (33/200)*t^2*v/4 ∧
    C*(234/1000) ≤ (33/200)*v := by
  have h0 := mul_le_mul m_lo t_bounds.1.le (by norm_num)
    (show 0 ≤ m by linarith [m_lo])
  have h1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) t_bounds.1.le 2)
    v_bounds.1.le (by norm_num) (sq_nonneg _)
  exact ⟨by linarith [C_bounds.2],by linarith [C_bounds.2],by linarith [C_bounds.2,v_bounds.1]⟩

private theorem scale_loss {b x : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    C*v*((1-b)*(min x (1/2)+b/4)) ≤
    (33/200)*((m+β/2*(1-b^2))^2+v^2*(x-b)^2-m^2) := by
  have hq : 0 ≤ 1-b^2 := by linarith [pow_le_pow_left₀ hb hb' 2]
  have h₀ := mul_le_mul_of_nonneg_right coef.1 (mul_nonneg v_pos.le hq)
  have h₁ := mul_le_mul_of_nonneg_right coef.2.1 (mul_nonneg v_pos.le (sq_nonneg (1-b^2)))
  have h₂ := mul_le_mul_of_nonneg_right coef.2.2 (mul_nonneg v_pos.le (sq_nonneg (x-b)))
  have h := mul_le_mul_of_nonneg_left (loss1 (x:=x) hb hb') (mul_nonneg C_pos.le v_pos.le)
  unfold β
  linarith only [h,h₀,h₁,h₂]

private theorem y_lower (g : Bool) (z y : ℝ) : v^2*(|τ g z y|-|z|)^2 ≤ y^2 := by
  have h := abs_abs_sub_abs_le_abs_sub (τ g z y) (-z)
  rw [abs_neg,τ,sub_neg_eq_add,sub_add_cancel,abs_div,abs_mul,abs_sg,one_mul,abs_of_pos v_pos] at h
  have h' := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) v_pos.le) ((le_div_iff₀ v_pos).mp h) 2
  rw [mul_pow,sq_abs,sq_abs] at h'
  rw [mul_comm]
  exact h'

theorem short_cap {g : Bool} {z a y l : ℝ} (hz : |z| ≤ 1) (ha : height z ≤ a)
    (hl : l^2 = a^2+y^2) : |short g z y| ≤ cap l := by
  have h0 := C_pos
  have h1 := v_pos
  have hw := (w_mem hz).1
  have hq : |short g z y| ≤ C*v*((1-|z|)*(min |τ g z y| (1/2)+|z|/4)) := by
    rw [short,abs_mul,abs_of_nonneg (show 0 ≤ C*v*w z by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_pos h0 h1).le
    apply mul_le_mul_of_nonneg_left _ hw
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact add_le_add (clip_le _) le_rfl
  apply hq.trans
  refine le_min ?_ ?_
  · have h := mul_le_mul_of_nonneg_left (loss0 (x:=|τ g z y|) (abs_nonneg z) hz) (mul_pos h0 h1).le
    linarith [mul_le_mul C_bounds.2.le v_bounds.2.le v_pos.le (by norm_num)]
  apply (scale_loss (abs_nonneg _) hz).trans
  have hp : 0 ≤ m+β/2*(1-|z|^2) := by
    have h' : 0 ≤ 1-|z|^2 := by linarith [pow_le_pow_left₀ (abs_nonneg _) hz 2]
    have hm : 0 ≤ m := by linarith [m_lo]
    have hb : 0 ≤ β := by linarith [β_bounds.1]
    positivity
  have hh := pow_le_pow_left₀ hp ((height_quad hz).trans ha) 2
  linarith only [hh,y_lower g z y,hl]

end
end Heptagon.ShortEdge
