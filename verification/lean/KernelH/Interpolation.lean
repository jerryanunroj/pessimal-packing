module

public import KernelH.Hermite

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Set Real Hermite

def Tlo (n q : ℝ) := cpol (T n) (T (n+1)) (slope (T n) - T (n+1) + T n)
  (T (n+1) - T n - slope (T (n+1))) q
def Lhi (n q : ℝ) := qpol (L (n+1)) (L n) (slope (L (n+1)) - L n + L (n+1)) (1-q)

private def T₁ (n x : ℝ) := slope (T (n+x))
private def T₂ (n x : ℝ) := t * T (n+x) * T₁ n x
private def T₃ (n x : ℝ) := t * ((T₁ n x)^2 + T (n+x) * T₂ n x)
private def T₄ (n x : ℝ) := t * (3*T₁ n x*T₂ n x + T (n+x) * T₃ n x)

private theorem tanD {n : ℝ} (hn : 0 ≤ n) (hu : n ≤ 5) :
    D (fun x => T (n+x)) (T₁ n) := by
  intro x hx
  have ha : 0 ≤ t*(n+x)/2 := by have := t_pos; have := hx.1; positivity
  have hb : t*(n+x)/2 < π/2 := by linarith [angle_lt (show n+x < 7 by linarith [hx.2])]
  have hc := cos_pos_of_mem_Ioo (x:=t*(n+x)/2) ⟨by linarith [pi_pos],hb⟩
  have h := ((((hasDerivAt_id' x).const_add n).const_mul t).div_const 2)
  have ht := (hasDerivAt_tan hc.ne').comp x h
  convert ht using 1 <;> try rfl
  unfold T₁ T slope
  rw [tan_eq_sin_div_cos]
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*t) (sin_sq_add_cos_sq (t*(n+x)/2))]

private theorem tanD₂ {n : ℝ} (hn : 0 ≤ n) (hu : n ≤ 5) : D (T₁ n) (T₂ n) := by
  intro x hx
  have h := ((((tanD hn hu x hx).pow 2).const_add 1).const_mul t).div_const 2
  convert h using 1 <;> try rfl
  simp only [T₂]
  norm_num
  ring

private theorem tanD₃ {n : ℝ} (hn : 0 ≤ n) (hu : n ≤ 5) : D (T₂ n) (T₃ n) := by
  intro x hx
  have h := ((tanD hn hu x hx).const_mul t).mul (tanD₂ hn hu x hx)
  convert h using 1 <;> try rfl
  unfold T₃
  ring

private theorem tanD₄ {n : ℝ} (hn : 0 ≤ n) (hu : n ≤ 5) : D (T₃ n) (T₄ n) := by
  intro x hx
  have h := (((tanD₂ hn hu x hx).pow 2).add
    ((tanD hn hu x hx).mul (tanD₃ hn hu x hx))).const_mul t
  convert h using 1 <;> try rfl
  unfold T₄
  norm_num; left
  ring

private theorem tan_signs {n x : ℝ} (hn : 0 ≤ n) (hu : n ≤ 5) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ T₃ n x ∧ 0 ≤ T₄ n x := by
  have hp := t_pos
  have hl := hx.1
  have hh : 0 ≤ T (n+x) := tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity)
    (by linarith [angle_lt (show n+x < 7 by linarith [hx.2])])
  have h1 : 0 ≤ T₁ n x := by unfold T₁ slope; positivity
  have h2 : 0 ≤ T₂ n x := by unfold T₂; positivity
  have h3 : 0 ≤ T₃ n x := by unfold T₃; positivity
  exact ⟨h3,by unfold T₄; positivity⟩

theorem Tlo_le {n q : ℝ} (hn : 0 ≤ n) (hu : n ≤ 5) (hq : q ∈ Icc (0:ℝ) 1) :
    Tlo n q ≤ T (n+q) := by
  obtain ⟨y,hy,he⟩ := cubic (tanD hn hu) (tanD₂ hn hu) (tanD₃ hn hu) (tanD₄ hn hu)
    hq (c:=slope (T n) - T (n+1) + T n) (e:=T (n+1) - T n - slope (T (n+1)))
    (by unfold T₁; ring_nf) (by unfold T₁; ring_nf)
  have h := (tan_signs hn hu hy).2
  simp only [add_zero] at he
  unfold Tlo
  linarith [mul_nonneg (mul_nonneg h (sq_nonneg q)) (sq_nonneg (q-1))]

theorem le_Lhi {n q : ℝ} (hn : 1 ≤ n) (hu : n ≤ 6) (hq : q ∈ Icc (0:ℝ) 1) :
    L (n+q) ≤ Lhi n q := by
  have hn' : 0 ≤ 6-n := by linarith
  have hu' : 6-n ≤ 5 := by linarith
  have hp : 1-q ∈ Icc (0:ℝ) 1 := ⟨by linarith [hq.2],by linarith [hq.1]⟩
  obtain ⟨y,hy,he⟩ := quadratic (tanD hn' hu') (tanD₂ hn' hu') (tanD₃ hn' hu') hp
    (c:=slope (T (6-n)) - T (7-n) + T (6-n)) (Or.inl rfl)
    (by unfold T₁; rw [add_zero,show 6-n+1=7-n by ring]; ring)
  have ht := (tan_signs hn' hu' hy).1
  simp only [add_zero,sub_zero,show 6-n+1=7-n by ring,
    show 6-n+(1-q)=7-(n+q) by ring] at he
  have hs := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht hp.1) (sub_nonpos.mpr hp.2)) hp.1
  rw [Lhi,L,L,L,show 7-(n+1)=6-n by ring]
  linarith

def w (z : ℝ) := 1-|z|
def height (z : ℝ) := u+cos (t*z)
def H (x : ℝ) := m+η*x+(β-η)*x*(1-x)
def Δ (x : ℝ) := (2*η-β)*x*(1-x)
def hfun (x : ℝ) := u+cos (t*(1-x))
private def h₁ (x : ℝ) := t*sin (t*(1-x))
private def h₂ (x : ℝ) := -t^2*cos (t*(1-x))
private def h₃ (x : ℝ) := -t^3*sin (t*(1-x))

theorem w_mem {z : ℝ} (hz : |z| ≤ 1) : w z ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hz,sub_le_self _ (abs_nonneg _)⟩

theorem height_eq (z : ℝ) : height z = hfun (w z) := by
  rw [height,hfun,w,sub_sub_cancel,← abs_of_pos t_pos,← abs_mul,cos_abs,abs_of_pos t_pos]

private theorem D₁ : D hfun h₁ := by
  intro x _
  have h := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).const_mul t).cos).const_add u
  convert h using 1 <;> try rfl
  simp only [h₁,Pi.sub_apply]
  ring

private theorem D₂ : D h₁ h₂ := by
  intro x _
  have h := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).const_mul t).sin).const_mul t
  convert h using 1 <;> try rfl
  simp only [h₂,Pi.sub_apply]
  ring

private theorem D₃ : D h₂ h₃ := by
  intro x _
  have h := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).const_mul t).cos).const_mul (-t^2)
  convert h using 1 <;> try rfl
  simp only [h₃,Pi.sub_apply]
  ring

private theorem hsign {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : h₃ x ≤ 0 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t_pos.le (sub_nonneg.mpr hx.2))
    (angle_lt (show 1-x < 7 by linarith [hx.1])).le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_pos t_pos 3).le) hs

private theorem h0 : hfun 0 = m := by simp [hfun,m,u]; ring
private theorem h1 : hfun 1 = d := by simp [hfun,d,add_comm]
private theorem h0' : h₁ 0 = β := by simp [h₁,β,v]
private theorem h1' : h₁ 1 = 0 := by simp [h₁]

theorem H_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    m+η*x ≤ H x ∧ H x ≤ hfun x ∧ hfun x ≤ H x + Δ x ∧ H x + Δ x ≤ d := by
  obtain ⟨y,hy,el⟩ := quadratic D₁ D₂ D₃ hx (c:=β-η) (Or.inl rfl)
    (by rw [h0,h1,h0']; unfold η d m; ring)
  obtain ⟨z,hz,eu⟩ := quadratic D₁ D₂ D₃ hx (c:=η) (Or.inr rfl)
    (by rw [h0,h1,h1']; unfold η d m; ring)
  rw [h0,h1] at el eu
  have h := sub_nonpos.mpr hx.2
  have l := mul_nonneg (mul_nonpos_of_nonpos_of_nonneg (hsign hy) hx.1 |> fun hh =>
    mul_nonneg_of_nonpos_of_nonpos hh h) (sub_nonneg.mpr hx.1)
  have r := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (hsign hz) hx.1) h) h
  have heta : 0 ≤ η := by linarith [η_bounds.1]
  have hbeta : 0 ≤ β-η := by linarith [β_bounds.1,η_bounds.2]
  have hm : d = m+η := by unfold d m η; ring
  rw [hm] at el eu ⊢
  unfold qpol at el eu
  unfold H Δ
  refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg hbeta hx.1) (sub_nonneg.mpr hx.2)),?_,
    ?_,?_⟩
  · linarith only [el,l]
  · linarith only [eu,r]
  · linarith only [mul_nonneg heta (sq_nonneg (1-x))]

theorem hfun_Lipschitz {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |hfun x - hfun y| ≤ β*|x-y| := by
  suffices ordered : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < b → |hfun b - hfun a| ≤ β*|b-a| by
    rcases lt_trichotomy x y with h|h|h
    · rw [abs_sub_comm,abs_sub_comm x y]
      exact ordered x hx y hy h
    · simp [h]
    · exact ordered y hy x hx h
  intro a ha b hb hab
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope hfun h₁ hab (D₁.cont ha.1 hb.2)
    (fun x hx => D₁ x (Icc_subset_Icc ha.1 hb.2 (Ioo_subset_Icc_self hx)))
  have hl := ha.1.trans hc.1.le
  have hu := hc.2.le.trans hb.2
  have hct := mul_nonneg t_pos.le (sub_nonneg.mpr hu)
  have ht : t*(1-c) ≤ t := by linarith [mul_nonneg t_pos.le hl]
  have sl := sin_nonneg_of_nonneg_of_le_pi hct (by linarith [ht,t_seven,t_pos])
  have su := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [t_seven,t_pos]) ht
  have hh : |h₁ c| ≤ β := by
    rw [h₁,abs_of_nonneg (mul_nonneg t_pos.le sl)]
    exact mul_le_mul_of_nonneg_left su t_pos.le
  rw [h,abs_div] at hh
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))).mp hh

end
end Heptagon.ShortEdge
