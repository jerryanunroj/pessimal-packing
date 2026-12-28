module

public import PeriodicMesh.Selected
public import Universal.Triangle

@[expose] public section

/- If two projected interiors meet, compare the affine height planes at
that point. Positive barycentric coordinates force equality at all six
vertices. Apply this first to the paraboloid, then to the secondary
heights on the resulting ties. -/
namespace Pessimal.Averaging.H7.PeriodicArea
noncomputable section
open Heptagon hiding Family densityOf turn det
open Seven (H copies)

variable {A : PlanePacking} {a b : ℂ} {T : Triangulation A a b}
  {p q r u v w : Pt} {x : ℂ}

private def plane (h : Heights) (p q r : Pt) (z : ℂ) : ℝ :=
  h p + (((z.re-p.x)*(r.y-p.y)-(z.im-p.y)*(r.x-p.x)) * (h q-h p) +
    ((q.x-p.x)*(z.im-p.y)-(q.y-p.y)*(z.re-p.x)) * (h r-h p)) / Heptagon.turn p q r

private theorem plane_excess (h : Heights) (h₀ : 0 < Heptagon.turn p q r) (s : Pt) :
    Heptagon.turn p q r * (h s - plane h p q r s.asC) = excess h p q r s := by
  have he : plane h p q r s.asC = h p +
      (Heptagon.turn p s r * (h q-h p) + Heptagon.turn p q s * (h r-h p)) / Heptagon.turn p q r := rfl
  rw [he,← sub_sub,mul_sub,mul_div_cancel₀ _ h₀.ne']
  unfold excess
  ring

private theorem plane_mix (h : Heights) (p q r : Pt) (a b c : ℂ) (s t : ℝ) :
    plane h p q r (a + s • (b-a) + t • (c-a)) =
      (1-s-t)*plane h p q r a + s*plane h p q r b + t*plane h p q r c := by
  simp only [plane,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem plane_interpolates (h : Heights) (h₀ : 0 < Heptagon.turn p q r) :
    plane h p q r p.asC = h p ∧ plane h p q r q.asC = h q ∧
    plane h p q r r.asC = h r := by
  have ha (s : Pt) (he : excess h p q r s = 0) : plane h p q r s.asC = h s := by
    rw [← plane_excess h h₀] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h₀.ne')).symm
  refine ⟨ha _ ?_,ha _ ?_,ha _ ?_⟩ <;> unfold excess Heptagon.turn <;> ring

private def Above (h : Heights) (p q r u v w : Pt) :=
  0 ≤ excess h p q r u ∧ 0 ≤ excess h p q r v ∧ 0 ≤ excess h p q r w

private def Aligned (h : Heights) (p q r u v w : Pt) :=
  excess h p q r u = 0 ∧ excess h p q r v = 0 ∧ excess h p q r w = 0

private theorem below (h : Heights) (hp : 0 < Heptagon.turn p q r) (hu : 0 < Heptagon.turn u v w)
    (hx : x ∈ tri u.asC v.asC w.asC) (h₁ : Above h p q r u v w) :
    plane h p q r x ≤ plane h u v w x ∧
      (plane h p q r x = plane h u v w x → Aligned h p q r u v w) := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
  have hst' : 0 < 1-s-t := by linarith
  obtain ⟨hu',hv',hw'⟩ := plane_interpolates h hu
  simp only [plane_mix,hu',hv',hw']
  let d (z : Pt) := h z - plane h p q r z.asC
  have hd (z : Pt) (hz : 0 ≤ excess h p q r z) : 0 ≤ d z := by
    rw [← plane_excess h hp] at hz
    exact nonneg_of_mul_nonneg_right hz hp
  have h2 := mul_nonneg hst'.le (hd u h₁.1)
  have h3 := mul_nonneg hs.le (hd v h₁.2.1)
  have h4 := mul_nonneg ht.le (hd w h₁.2.2)
  dsimp only [d] at h2 h3 h4
  constructor
  · linarith only [h2,h3,h4]
  intro he
  have hzero {z : Pt} {l : ℝ} (hl : 0 < l) (hd : l * (h z - plane h p q r z.asC) = 0) :
      excess h p q r z = 0 := by
    rw [← plane_excess h hp,(mul_eq_zero.mp hd).resolve_left hl.ne',mul_zero]
  refine ⟨hzero hst' ?_,hzero hs ?_,hzero ht ?_⟩ <;> linarith only [he,h2,h3,h4]

private theorem tie (h : Heights) (hp : 0 < Heptagon.turn p q r) (hu : 0 < Heptagon.turn u v w)
    (hx : x ∈ tri p.asC q.asC r.asC) (hy : x ∈ tri u.asC v.asC w.asC)
    (h₁ : Above h p q r u v w) (h₂ : Above h u v w p q r) :
    Aligned h p q r u v w ∧ Aligned h u v w p q r := by
  obtain ⟨h3,h4⟩ := below h hp hu hy h₁
  obtain ⟨h5,h6⟩ := below h hu hp hx h₂
  have he := h3.antisymm h5
  exact ⟨h4 he,h6 he.symm⟩

private theorem primary (h : Face A p q r) (k : Face A u v w) : Above pointSize p q r u v w :=
  ⟨h.excess_nonneg k.first,h.excess_nonneg k.second,h.excess_nonneg k.third⟩

/-- Empty-disk faces with overlapping interiors lie on the same circumcircle. -/
theorem tied_faces (h : Face A p q r) (g : Face A u v w)
    (hx : x ∈ tri p.asC q.asC r.asC) (hy : x ∈ tri u.asC v.asC w.asC) :
    excess pointSize p q r u = 0 ∧ excess pointSize p q r v = 0 ∧
      excess pointSize p q r w = 0 :=
  (tie pointSize h.direct g.direct hx hy (primary h g) (primary g h)).1

private theorem secondary (h : T.Selected p q r) (k : Face A u v w)
    (ht : Aligned pointSize p q r u v w) : Above T.height p q r u v w :=
  ⟨h.2 _ k.first ht.1,h.2 _ k.second ht.2.1,h.2 _ k.third ht.2.2⟩

private theorem shared_first (hp : 0 < Heptagon.turn p q r) (hu : 0 < Heptagon.turn p v w)
    (hv : v=p ∨ v=q ∨ v=r) (hw : w=p ∨ w=q ∨ w=r) : v=q ∧ w=r := by
  rcases hv with e|e|e <;> rcases hw with f|f|f <;> subst v <;> subst w <;>
    first | exact ⟨rfl,rfl⟩ | (unfold Heptagon.turn at hp hu; exfalso; linarith only [hp,hu])

private theorem rotate_or {U V W : Prop} : U ∨ V ∨ W → V ∨ W ∨ U
  | .inl h => .inr (.inr h)
  | .inr (.inl h) => .inl h
  | .inr (.inr h) => .inr (.inl h)

/-- Common interior forces the two selected triangles to agree up to cyclic order. -/
theorem overlap (hSat : Saturated H (copies A)) (h : T.Selected p q r) (g : T.Selected u v w)
    (hx : x ∈ tri p.asC q.asC r.asC) (hy : x ∈ tri u.asC v.asC w.asC) :
    (u=p ∧ v=q ∧ w=r) ∨ (u=q ∧ v=r ∧ w=p) ∨ (u=r ∧ v=p ∧ w=q) := by
  obtain ⟨h1,h2⟩ := tie pointSize h.1.direct g.1.direct hx hy (primary h.1 g.1) (primary g.1 h.1)
  obtain ⟨h3,_⟩ := tie T.height h.1.direct g.1.direct hx hy (secondary h g.1 h1) (secondary g h.1 h2)
  have mem {s : Pt} (hs : s ∈ A.centers) (ha : excess pointSize p q r s = 0)
      (hb : excess T.height p q r s = 0) : s=p ∨ s=q ∨ s=r := by
    by_contra! he
    rcases T.strict hSat h hs he.1 he.2.1 he.2.2 with hz|hz
    · exact hz.ne' ha
    · exact hz.2.ne' hb
  have hv := mem g.1.second h1.2.1 h3.2.1
  have hw := mem g.1.third h1.2.2 h3.2.2
  have hu := g.1.direct
  rcases mem g.1.first h1.1 h3.1 with e|e|e
  · rw [e] at hu
    exact Or.inl ⟨e,shared_first h.1.direct hu hv hw⟩
  · rw [e] at hu
    exact Or.inr (Or.inl ⟨e,shared_first h.1.rotate.direct hu (rotate_or hv) (rotate_or hw)⟩)
  · rw [e] at hu
    exact Or.inr (Or.inr ⟨e,shared_first h.1.rotate.rotate.direct hu
      (rotate_or (rotate_or hv)) (rotate_or (rotate_or hw))⟩)

end
end Pessimal.Averaging.H7.PeriodicArea
