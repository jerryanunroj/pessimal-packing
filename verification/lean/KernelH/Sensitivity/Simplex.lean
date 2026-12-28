module

public import KernelH.Sensitivity.Transfer
public import KernelH.Sensitivity.Interpolation

@[expose] public section

/- On the simplex, identify the perturbed homogeneous polynomials
directly with the expressions in Fit used for the geometric estimate. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Table

variable {p : Bary}

private theorem weight_product (hp : p.ok) (a : Line) (ha : a.r.ready = true) :
    (data a p.a p.b p.c).w * (data a p.a p.b p.c).z =
    w (a.fit p).p.z * (a.fit p).p.z := by
  rw [data_w,data_z]
  exact congrArg (fun t => t * (a.fit p).p.z) (Row.wt_eq ha hp)

/-- This is Fit.lowerPoly with only the three intercepts changed. -/
def lowerAt (r : ℝ) (a b c : Fit) (n₀ n₁ n₂ : ℕ) :=
  16*(intercept a r+intercept b r+intercept c r-critical) +
    Fit.below a b c n₀ + Fit.below b c a n₁ + Fit.below c a b n₂

private theorem lowerAt_delta (r : ℝ) (a b c : Fit) (n₀ n₁ n₂ : ℕ) :
    lowerAt r a b c n₀ n₁ n₂ - Fit.lowerPoly a b c n₀ n₁ n₂ =
    -16*C*v*(r-1/4)*(w a.p.z*a.p.z+w b.p.z*b.p.z+w c.p.z*c.p.z) := by
  unfold lowerAt Fit.lowerPoly
  linarith only [intercept_change a r,intercept_change b r,intercept_change c r]

theorem transfer_simplex (hp : p.ok) (t : Tile) (r : ℝ) (ha : t.a.ready = true)
    (hb : t.b.ready = true) (hc : t.c.ready = true)
    (na : t.a.n ≠ 0) (nb : t.b.n ≠ 0) (nc : t.c.n ≠ 0) :
    transfer t r p.a p.b p.c =
      lowerAt r (t.a.fit p true) (t.b.fit p true) (t.c.fit p true) t.a.n t.b.n t.c.n := by
  let a : Line := ⟨t.a,true⟩
  let b : Line := ⟨t.b,true⟩
  let c : Line := ⟨t.c,true⟩
  have h := affine_change (data a p.a p.b p.c) (data b p.a p.b p.c) (data c p.a p.b p.c)
    (p.a+p.b+p.c) r (a.ar.eval p.a p.b p.c) (b.ar.eval p.a p.b p.c) (c.ar.eval p.a p.b p.c)
  have he : transfer t (1/4) p.a p.b p.c =
      Fit.lowerPoly (a.fit p) (b.fit p) (c.fit p) t.a.n t.b.n t.c.n := by
    rw [transfer_quarter t na nb nc]
    exact Line.eval_poly (a:=a) (b:=b) (c:=c) hp ha hb hc
  change transfer t r p.a p.b p.c - transfer t (1/4) p.a p.b p.c = _ at h
  rw [he,weight_product hp a ha,weight_product hp b hb,weight_product hp c hc,hp.2.2.2,
    one_pow,mul_one] at h
  exact sub_left_injective
    (h.trans (lowerAt_delta r (a.fit p) (b.fit p) (c.fit p) t.a.n t.b.n t.c.n).symm)

private def fitData (n : ℕ) (a : Fit) : Datum :=
  ⟨w a.p.z,a.p.z,bit a.b,sg a.p.g,H (w a.p.z),Δ (w a.p.z),
    Tlo n (a.p.x-n),Lhi n (a.p.x-n)⟩

private theorem fit_aff (a : Fit) (n : ℕ) :
    (fitData n a).aff 1 (1/4) a.ρ = a.f := by
  simp only [fitData,Datum.aff,Fit.f,Fit.act]
  ring

private theorem fit_piece (a b c : Fit) (n m l : ℕ) (hn : n ≠ 0) :
    Datum.piece (fitData n a) (fitData m b) (fitData l c) 1 b.ρ c.ρ =
      Fit.below a b c n := by
  simp only [fitData,Datum.piece,Datum.gap,Datum.down,Datum.up,Datum.shift,Fit.below,
    ite_eq_right hn,Fit.Rbound,Fit.lowD,Fit.lowU,Fit.k,Fit.act,mul_one,sq]
  ring

private theorem fit_full (a b c : Fit) (n m l : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) :
    Datum.full (fitData n a) (fitData m b) (fitData l c) 1 (1/4) a.ρ b.ρ c.ρ =
      Fit.lowerPoly a b c n m l := by
  rw [Datum.full,fit_aff,fit_aff,fit_aff,fit_piece a b c _ _ _ hn,
    fit_piece b c a _ _ _ hm,fit_piece c a b _ _ _ hl]
  simp only [Fit.lowerPoly,mul_one,one_mul]

/-- Only the middle interpolated slope is changed. -/
def middle (p : Bary) (μ : ℝ) : Fit :=
  { (starB 1).fit p with ρ := p.c+(1-μ)*p.a }

theorem middle_valid (hp : p.ok) {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) :
    (middle p μ).valid := by
  have h := (Row.sound (r:=t223_0.b) (by decide) hp true).1.1
  have hz : (middle p μ).p.z = -p.b := by
    norm_num [middle,starB,t223_0,Line.fit,Row.fit,Row.pose,Row.z,Bary.lin]
  refine ⟨h,add_nonneg hp.2.2.1 (mul_nonneg (sub_nonneg.mpr hμ') hp.1),?_⟩
  rw [w,hz,abs_neg,abs_of_nonneg hp.2.1]
  change p.c+(1-μ)*p.a ≤ _
  linarith only [hp.2.2.2,mul_nonneg hμ hp.1]

def starFit (p : Bary) (μ : ℝ) :=
  Fit.lowerPoly (starA.fit p) (middle p μ) (starC.fit p) 2 2 2

private theorem starFit_quad (p : Bary) (μ : ℝ) :
    starFit p μ = interpolate μ (starFit p 0) (starFit p (1/2)) (starFit p 1) := by
  have he (m : ℝ) : starFit p m = Datum.full (fitData 2 (starA.fit p))
      (fitData 2 (middle p 0)) (fitData 2 (starC.fit p)) 1 (1/4)
      (starA.fit p).ρ (p.c+(1-m)*p.a) (starC.fit p).ρ :=
    (fit_full (starA.fit p) (middle p m) (starC.fit p) 2 2 2
      (by decide) (by decide) (by decide)).symm
  simp only [he]
  exact full_interpolation _ _ _ _ _ _ _ _ _ _

private theorem sample_simplex (hp : p.ok) (k : ℕ) (hb : (starB k).r.ready = true) :
    starPoly (1-(k:ℝ)/2) p.a p.b p.c = starFit p (1-(k:ℝ)/2) := by
  have he : (starB k).fit p = middle p (1-(k:ℝ)/2) := by
    have hρ : ((starB k).fit p).ρ = p.c+(1-(1-(k:ℝ)/2))*p.a := by
      norm_num [Line.fit,Row.fit,Row.rho,Bary.lin,starB,t223_0]
      ring
    change Fit.mk _ ((starB k).fit p).ρ _ = _
    rw [hρ]
    rfl
  have h := Line.eval_poly (a:=starA) (b:=starB k) (c:=starC) hp (by decide) hb (by decide)
  rw [he] at h
  rw [sample_exact]
  exact h

/-- The identity with the geometric lower polynomial is exact for all μ.
The middle slope is admissible whenever 0 ≤ μ ≤ 1. -/
theorem star_simplex (hp : p.ok) (μ : ℝ) : starPoly μ p.a p.b p.c = starFit p μ := by
  have h₀ : starPoly 0 p.a p.b p.c = starFit p 0 := by
    simpa using sample_simplex hp 2 (by decide)
  have h₁ : starPoly (1/2) p.a p.b p.c = starFit p (1/2) := by
    have h := sample_simplex hp 1 (by decide)
    rwa [show 1-((1:ℕ):ℝ)/2 = 1/2 by norm_num] at h
  have h₂ : starPoly 1 p.a p.b p.c = starFit p 1 := by
    simpa using sample_simplex hp 0 (by decide)
  rw [star_interpolation,h₀,h₁,h₂,← starFit_quad]

end
end Heptagon.ShortEdge.Sensitivity
