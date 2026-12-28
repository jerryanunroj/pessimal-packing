module

public import KernelH.Sensitivity.Model

@[expose] public section

/- Pointwise interpolation for the slope perturbation. Its validity
follows from the degree in μ of the formula, independently of any
coefficient signs. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section

def interpolate (μ a b c : ℝ) :=
  (1-μ)*(1-2*μ)*a + 4*μ*(1-μ)*b + μ*(2*μ-1)*c

private def Lin (f : ℝ → ℝ) := ∃ b c, ∀ μ : ℝ, f μ = b*μ+c
private def Quad (f : ℝ → ℝ) := ∀ μ, f μ = interpolate μ (f 0) (f (1/2)) (f 1)

private theorem constant (c : ℝ) : Lin (fun _ => c) := ⟨0,c,by intro; ring⟩

variable {f g : ℝ → ℝ}

private theorem Lin.add (h : Lin f) (k : Lin g) : Lin (fun x => f x + g x) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,d,hf⟩ := k
  exact ⟨a+c,b+d,fun x => by simp only [he,hf]; ring⟩

private theorem Lin.sub (h : Lin f) (k : Lin g) : Lin (fun x => f x - g x) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,d,hf⟩ := k
  exact ⟨a-c,b-d,fun x => by simp only [he,hf]; ring⟩

private theorem Lin.left (h : Lin f) (c : ℝ) : Lin (fun x => c * f x) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨c*a,c*b,fun x => by simp only [he]; ring⟩

private theorem Lin.right (h : Lin f) (c : ℝ) : Lin (fun x => f x * c) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨a*c,b*c,fun x => by simp only [he]; ring⟩

private theorem Lin.quad (h : Lin f) : Quad f := by
  obtain ⟨a,b,he⟩ := h
  intro μ
  simp only [he,interpolate]
  ring

private theorem Lin.mul (h : Lin f) (k : Lin g) : Quad (fun x => f x * g x) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,d,hf⟩ := k
  intro μ
  simp only [he,hf,interpolate]
  ring

private theorem Quad.add (h : Quad f) (k : Quad g) : Quad (fun x => f x + g x) := by
  intro μ
  dsimp only
  rw [h μ,k μ]
  unfold interpolate
  ring

private theorem Quad.sub (h : Quad f) (k : Quad g) : Quad (fun x => f x - g x) := by
  intro μ
  dsimp only
  rw [h μ,k μ]
  unfold interpolate
  ring

private theorem Quad.left (h : Quad f) (c : ℝ) : Quad (fun x => c * f x) := by
  intro μ
  dsimp only
  rw [h μ]
  unfold interpolate
  ring

private theorem Quad.right (h : Quad f) (c : ℝ) : Quad (fun x => f x * c) := by
  intro μ
  dsimp only
  rw [h μ]
  unfold interpolate
  ring

private theorem Lin.aff (h : Lin f) (a : Datum) (s r : ℝ) :
    Lin (fun μ => a.aff s r (f μ)) :=
  ((constant _).add ((h.left a.bit).right _)).left _

private theorem Lin.down (h : Lin f) (a : Datum) (s : ℝ) :
    Lin (fun μ => a.down s (f μ)) :=
  (constant _).sub (((h.left a.bit).left (C*a.sign)).left (2*s))

private theorem Lin.up (h : Lin f) (a : Datum) (s : ℝ) :
    Lin (fun μ => a.up s (f μ)) :=
  (constant _).add (((h.left a.bit).left (C*a.sign)).left (2*s))

private theorem Lin.gap (h : Lin f) (k : Lin g) (b c : Datum) (s : ℝ) :
    Quad (fun μ => b.gap c s (f μ) (g μ)) := by
  have d := (h.down b s).sub (k.up c s)
  have u := ((h.left b.bit).add (k.left c.bit)).left (4*C)
  have l := (((constant (2*η*s)).add u).left (b.err+c.err)).right s
  exact (d.mul d).add l.quad

private theorem Lin.piece (h : Lin f) (k : Lin g) (a b c : Datum) (s : ℝ) :
    Quad (fun μ => a.piece b c s (f μ) (g μ)) := by
  have d := (h.down b s).add (k.up c s)
  exact ((d.left a.tan).mul d).sub (((h.gap k b c s).left a.cot).right s)

private theorem full_quad (a b c : Datum) (s r α γ : ℝ) (h : Lin f) :
    Quad (fun μ => a.full b c s r α (f μ) γ) := by
  have d := (((constant (a.aff s r α)).add (h.aff b s r)).add
    (constant (c.aff s r γ))).sub (constant (s*s*critical))
  have l := ((((((d.left 16).right s).right s).right s).right s).right s).quad
  exact ((l.add (h.piece (constant γ) a b c s)).add
    ((constant γ).piece (constant α) b c a s)).add ((constant α).piece h c a b s)

theorem full_interpolation (a b c : Datum) (s r α γ x z μ : ℝ) :
    a.full b c s r α (z+(1-μ)*x) γ =
      interpolate μ (a.full b c s r α (z+(1-0)*x) γ)
        (a.full b c s r α (z+(1-1/2)*x) γ) (a.full b c s r α (z+(1-1)*x) γ) := by
  have h : Lin (fun μ => z+(1-μ)*x) := ⟨-x,z+x,by intro; ring⟩
  exact full_quad a b c s r α γ h μ

theorem star_interpolation (μ x y z : ℝ) :
    starPoly μ x y z = interpolate μ (starPoly 0 x y z) (starPoly (1/2) x y z)
      (starPoly 1 x y z) :=
  full_interpolation _ _ _ _ _ _ _ x z μ

theorem star_expansion (μ : ℝ) : Expansion (starPoly μ) (fun i =>
    interpolate μ (coeff (asForm (sample 2)) i) (coeff (asForm (sample 1)) i)
      (coeff (asForm (sample 0)) i)) := by
  have he : starPoly μ = fun x y z =>
      interpolate μ (asForm (sample 2) x y z) (asForm (sample 1) x y z)
        (asForm (sample 0) x y z) := by
    funext x y z
    rw [star_interpolation,sample_zero,sample_mid,sample_one]
  rw [he]
  have h (k : ℕ) : Expansion (asForm (sample k)) (coeff (asForm (sample k))) :=
    (of_packet (sample k)).1.expansion
  exact (((h 2).scale ((1-μ)*(1-2*μ))).add ((h 1).scale (4*μ*(1-μ)))).add
    ((h 0).scale (μ*(2*μ-1)))

def P (i : ℕ) (μ : ℝ) := coeff (starPoly μ) i
def quadratic (i : ℕ) := 2*(P i 0 + P i 1 - 2*P i (1/2))
def linear (i : ℕ) := P i 1 - P i 0 - quadratic i

theorem P_interpolation (i : ℕ) (μ : ℝ) :
    P i μ = interpolate μ (P i 0) (P i (1/2)) (P i 1) := by
  unfold P
  rw [sample_zero,sample_mid,sample_one,(star_expansion μ).coeff_eq]

/-- Exact quadratic recovery at all 36 ordinary coefficients. -/
theorem P_quadratic (i : ℕ) (μ : ℝ) :
    P i μ = quadratic i * μ^2 + linear i * μ + P i 0 := by
  rw [P_interpolation]
  unfold interpolate linear quadratic
  ring

end
end Heptagon.ShortEdge.Sensitivity
