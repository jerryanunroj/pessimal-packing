module

public import KernelH.Numerics

@[expose] public section

/- Hermite interpolation on a unit interval, proved by Rolle's theorem.
   The parameters after the endpoint values are the excess slopes with
   respect to the secant, with the right excess taken inward. -/

namespace Heptagon.ShortEdge
noncomputable section
open Set

def qpol (a b c x : ℝ) := (1-x)*a+x*b+x*(1-x)*c
def cpol (a b c e x : ℝ) := (1-x)*a+x*b+x*(1-x)*((1-x)*c+x*e)

namespace Hermite

def D (f g : ℝ → ℝ) := ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x

variable {f f₁ f₂ f₃ f₄ : ℝ → ℝ}

theorem D.sub {g h : ℝ → ℝ} (hf : D f f₁) (hg : D g h) :
    D (fun x => f x - g x) (fun x => f₁ x - h x) :=
  fun x hx => (hf x hx).sub (hg x hx)

theorem D.cont (h : D f f₁) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : ContinuousOn f (Icc a b) :=
  fun x hx => (h x (Icc_subset_Icc ha hb hx)).continuousAt.continuousWithinAt

theorem D.rolle (h : D f f₁) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (ea : f a = 0) (eb : f b = 0) : ∃ x ∈ Ioo a b, f₁ x = 0 :=
  exists_hasDerivAt_eq_zero hab (h.cont ha hb) (ea.trans eb.symm)
    (fun x hx => h x (Icc_subset_Icc ha hb (Ioo_subset_Icc_self hx)))

private theorem twice (h₁ : D f f₁) (h₂ : D f₁ f₂) {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hc : c ≤ 1) (ea : f a = 0) (eb : f b = 0) (ec : f c = 0) :
    ∃ x ∈ Ioo (0:ℝ) 1, f₂ x = 0 := by
  obtain ⟨p,⟨pal,pbu⟩,ep⟩ := h₁.rolle ha hab (hbc.le.trans hc) ea eb
  obtain ⟨q,⟨qbl,qcu⟩,eq⟩ := h₁.rolle (ha.trans hab.le) hbc hc eb ec
  obtain ⟨x,⟨xl,xu⟩,ex⟩ := h₂.rolle (ha.trans pal.le) (pbu.trans qbl) (qcu.le.trans hc) ep eq
  exact ⟨x,⟨ha.trans_lt (pal.trans xl),(xu.trans qcu).trans_le hc⟩,ex⟩

private theorem three (h₁ : D f f₁) (h₂ : D f₁ f₂) (h₃ : D f₂ f₃)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (e0 : f 0 = 0) (ex : f x = 0) (e1 : f 1 = 0)
    (endpt : f₁ 0 = 0 ∨ f₁ 1 = 0) : ∃ y ∈ Ioo (0:ℝ) 1, f₃ y = 0 := by
  obtain ⟨p,⟨pl,pu⟩,ep⟩ := h₁.rolle le_rfl hx.1 hx.2.le e0 ex
  obtain ⟨q,⟨ql,qu⟩,eq⟩ := h₁.rolle hx.1.le hx.2 le_rfl ex e1
  rcases endpt with h|h
  · exact twice h₂ h₃ le_rfl pl (pu.trans ql) qu.le h ep eq
  · exact twice h₂ h₃ pl.le (pu.trans ql) qu le_rfl ep eq h

private theorem four (h₁ : D f f₁) (h₂ : D f₁ f₂) (h₃ : D f₂ f₃) (h₄ : D f₃ f₄)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (e0 : f 0 = 0) (ex : f x = 0) (e1 : f 1 = 0)
    (d0 : f₁ 0 = 0) (d1 : f₁ 1 = 0) : ∃ y ∈ Ioo (0:ℝ) 1, f₄ y = 0 := by
  obtain ⟨p,⟨pl,pu⟩,ep⟩ := h₁.rolle le_rfl hx.1 hx.2.le e0 ex
  obtain ⟨q,⟨ql,qu⟩,eq⟩ := h₁.rolle hx.1.le hx.2 le_rfl ex e1
  obtain ⟨u,⟨ul,uu⟩,eu⟩ := h₂.rolle le_rfl pl (pu.le.trans hx.2.le) d0 ep
  obtain ⟨v,⟨vl,vu⟩,ev⟩ := h₂.rolle pl.le (pu.trans ql) qu.le ep eq
  obtain ⟨w,⟨wl,wu⟩,ew⟩ := h₂.rolle (hx.1.le.trans ql.le) qu le_rfl eq d1
  exact twice h₃ h₄ ul.le (uu.trans vl) (vu.trans wl) wu.le eu ev ew

private def P (a b c d e x : ℝ) := a+b*x+c*x^2+d*x^3+e*x^4

private theorem DP (a b c d e : ℝ) : D (P a b c d e) (P b (2*c) (3*d) (4*e) 0) := by
  intro x _
  have h := ((((hasDerivAt_const x a).add ((hasDerivAt_id' x).const_mul b)).add
    ((hasDerivAt_pow 2 x).const_mul c)).add ((hasDerivAt_pow 3 x).const_mul d)).add
      ((hasDerivAt_pow 4 x).const_mul e)
  convert h using 1 <;> try rfl
  unfold P
  norm_num
  ring

/-- Quadratic error formula. The repeated node r is either endpoint. -/
theorem quadratic (h₁ : D f f₁) (h₂ : D f₁ f₂) (h₃ : D f₂ f₃)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {r c : ℝ} (hr : r = 0 ∨ r = 1)
    (hc : f₁ r = f 1 - f 0 + (1-2*r)*c) :
    ∃ y ∈ Icc (0:ℝ) 1, 6*(f x - qpol (f 0) (f 1) c x) = f₃ y*x*(x-1)*(x-r) := by
  rcases hx.1.eq_or_lt with eq|xl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [← eq]; simp [qpol]⟩
  rcases hx.2.eq_or_lt with eq|xu
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [eq]; simp [qpol]⟩
  let z := (f x - qpol (f 0) (f 1) c x)/(x*(x-1)*(x-r))
  have hz : z * (x*(x-1)*(x-r)) = f x - qpol (f 0) (f 1) c x := by
    apply div_mul_cancel₀
    rcases hr with hr|hr <;> rw [hr] <;>
      exact mul_ne_zero (mul_ne_zero xl.ne' (by linarith)) (by linarith)
  let b := f 1-f 0+c+z*r
  let d := -c-z*(1+r)
  have dp := DP (f 0) b d z 0
  have dq := DP b (2*d) (3*z) (4*0) 0
  have ds := DP (2*d) (2*(3*z)) (3*(4*0)) (4*0) 0
  obtain ⟨y,hy,he⟩ := three (h₁.sub dp) (h₂.sub dq) (h₃.sub ds) ⟨xl,xu⟩
    (by simp [P])
    (by unfold P b d; unfold qpol at hz; linarith)
    (by unfold P b d; ring)
    (by
      rcases hr with hr|hr
      · left; unfold P b d; rw [hr] at hc ⊢; linarith
      · right; unfold P b d; rw [hr] at hc ⊢; linarith)
  refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
  have hy' : f₃ y = 6*z := by unfold P at he; linarith
  rw [hy',← hz]
  ring

/-- Cubic error formula with a value and a slope at both endpoints. -/
theorem cubic (h₁ : D f f₁) (h₂ : D f₁ f₂) (h₃ : D f₂ f₃) (h₄ : D f₃ f₄)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {c e : ℝ}
    (hc : f₁ 0 = f 1 - f 0 + c) (he : f₁ 1 = f 1 - f 0 - e) :
    ∃ y ∈ Icc (0:ℝ) 1, 24*(f x - cpol (f 0) (f 1) c e x) = f₄ y*x^2*(x-1)^2 := by
  rcases hx.1.eq_or_lt with eq|xl
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [← eq]; simp [cpol]⟩
  rcases hx.2.eq_or_lt with eq|xu
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [eq]; simp [cpol]⟩
  let z := (f x - cpol (f 0) (f 1) c e x)/(x^2*(x-1)^2)
  have hz : z * (x^2*(x-1)^2) = f x - cpol (f 0) (f 1) c e x :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ xl.ne') (pow_ne_zero _ (by linarith)))
  let b := f 1-f 0+c
  let d := e-2*c+z
  let u := c-e-2*z
  have dp := DP (f 0) b d u z
  have dq := DP b (2*d) (3*u) (4*z) 0
  have ds := DP (2*d) (2*(3*u)) (3*(4*z)) (4*0) 0
  have dt := DP (2*(3*u)) (2*(3*(4*z))) (3*(4*0)) (4*0) 0
  obtain ⟨y,hy,he'⟩ := four (h₁.sub dp) (h₂.sub dq) (h₃.sub ds) (h₄.sub dt) ⟨xl,xu⟩
    (by simp [P])
    (by unfold P b d u; unfold cpol at hz; linarith)
    (by unfold P b d u; ring)
    (by unfold P b d u; linarith)
    (by unfold P b d u; linarith)
  refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
  have hy' : f₄ y = 24*z := by unfold P at he'; linarith
  rw [hy',← hz]
  ring

end Hermite
end
end Heptagon.ShortEdge
