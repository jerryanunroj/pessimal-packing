module

public import KernelH.Polynomial

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section

/-- One row evaluated at a vertex of the barycentric simplex. -/
structure Sample where
  g : Bool
  i : Bool
  n : ℕ
  u : Node

namespace Sample
def x (a : Sample) := a.n+a.u.q
def fit (a : Sample) : Fit :=
  ⟨⟨a.g,a.u.z,a.x⟩,(a.u.r:ℝ)/2,a.i⟩
def edge (a : Sample) : Bool := a.n != 0 && a.u.q ≤ 1
def base (a b c : Sample) : Bool :=
  a.u.z = 0 && b.u.z.natAbs = 1 && c.u.z.natAbs = 1 &&
  a.x = 2 && b.x = (if a.g then 3 else 2) && c.x = (if a.g then 2 else 3) &&
  a.i && a.u.r = 2 && b.u.r = 0 && c.u.r = 0
def model (a b c : Sample) : Bool :=
  a.edge && b.edge && c.edge && (base a b c || base b c a || base c a b)

variable {a b c : Sample}

theorem edge_sound (h : a.edge = true) : a.fit.endpoint a.n := by
  simp [edge] at h
  refine ⟨h.1,?_⟩
  have hq := h.2
  rcases (show a.u.q = 0 ∨ a.u.q = 1 by omega) with e|e <;> simp [fit,x,e]

theorem base_sound (h : base a b c = true) : Fit.base a.fit b.fit c.fit := by
  simp only [base,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hx⟩,hy⟩,hz⟩,hi⟩,hr⟩,hs⟩,ht⟩ := h
  have h₁ : |(b.u.z:ℝ)| = 1 := by
    simpa using congrArg (fun n : ℕ => (n:ℝ)) hb
  have h₂ : |(c.u.z:ℝ)| = 1 := by
    simpa using congrArg (fun n : ℕ => (n:ℝ)) hc
  simp [Fit.base,fit,ha,h₁,h₂,hx,hy,hz,hi,hr,hs,ht,Fit.act,bit,apply_ite Nat.cast]

theorem model_sound (h : model a b c = true) :
    Fit.model a.fit b.fit c.fit ∧
    Fit.lowerPoly a.fit b.fit c.fit a.n b.n c.n = 0 := by
  simp only [model,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hm⟩ := h
  have he : Fit.model a.fit b.fit c.fit := by
    rcases hm with (h|h)|h
    · exact Or.inl (base_sound h)
    · exact Or.inr (Or.inl (base_sound h))
    · exact Or.inr (Or.inr (base_sound h))
  exact ⟨he,he.poly_zero (edge_sound ha) (edge_sound hb) (edge_sound hc)⟩

end Sample

namespace Line

def sample (a : Line) (j : Row → Node) : Sample := ⟨a.r.g,a.i,a.r.n,j a.r⟩

def verify (a b c : Line) : Bool :=
  let s := (poly a b c).pack
  s.check &&
    (s.strict 7 || Sample.model (a.sample Row.a) (b.sample Row.a) (c.sample Row.a)) &&
    (s.strict 56 || Sample.model (a.sample Row.b) (b.sample Row.b) (c.sample Row.b)) &&
    (s.strict 0 || Sample.model (a.sample Row.c) (b.sample Row.c) (c.sample Row.c))

theorem fit₀ (a : Line) : a.fit Bary.at₀ = (a.sample Row.a).fit := by
  simp [fit,Row.fit,Row.pose,Row.rho,Row.z,Row.q,Bary.at₀,Bary.lin,sample,Sample.fit,Sample.x]
theorem fit₁ (a : Line) : a.fit Bary.at₁ = (a.sample Row.b).fit := by
  simp [fit,Row.fit,Row.pose,Row.rho,Row.z,Row.q,Bary.at₁,Bary.lin,sample,Sample.fit,Sample.x]
theorem fit₂ (a : Line) : a.fit Bary.at₂ = (a.sample Row.c).fit := by
  simp [fit,Row.fit,Row.pose,Row.rho,Row.z,Row.q,Bary.at₂,Bary.lin,sample,Sample.fit,Sample.x]

variable {a b c : Line} {p : Bary}

theorem verify_sound (ha : a.r.ready = true) (hb : b.r.ready = true) (hc : c.r.ready = true)
    (hv : verify a b c = true) (h : p.ok) :
    0 ≤ Fit.lowerPoly (a.fit p) (b.fit p) (c.fit p) a.r.n b.r.n c.r.n ∧
    (Fit.lowerPoly (a.fit p) (b.fit p) (c.fit p) a.r.n b.r.n c.r.n ≤ 0 →
      Fit.model (a.fit p) (b.fit p) (c.fit p)) := by
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true] at hv
  obtain ⟨⟨⟨test,v₀⟩,v₁⟩,v₂⟩ := hv
  have h₀ := fun e => Sample.model_sound (v₀.resolve_left e)
  have h₁ := fun e => Sample.model_sound (v₁.resolve_left e)
  have h₂ := fun e => Sample.model_sound (v₂.resolve_left e)
  have z₀ : (poly a b c).pack.strict 7 ≠ true → (poly a b c).eval 1 0 0 = 0 := by
    intro e
    have bnd := eval_poly Bary.ok₀ ha hb hc
    rw [fit₀,fit₀,fit₀] at bnd
    exact bnd.trans (h₀ e).2
  have z₁ : (poly a b c).pack.strict 56 ≠ true → (poly a b c).eval 0 1 0 = 0 := by
    intro e
    have bnd := eval_poly Bary.ok₁ ha hb hc
    rw [fit₁,fit₁,fit₁] at bnd
    exact bnd.trans (h₁ e).2
  have z₂ : (poly a b c).pack.strict 0 ≠ true → (poly a b c).eval 0 0 1 = 0 := by
    intro e
    have bnd := eval_poly Bary.ok₂ ha hb hc
    rw [fit₂,fit₂,fit₂] at bnd
    exact bnd.trans (h₂ e).2
  have sign := (poly a b c).nonneg test z₀ z₁ z₂ h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [eval_poly h ha hb hc] at sign
  refine ⟨sign.1,?_⟩
  intro le
  rcases sign.2 le with ⟨x,y,z,e⟩|⟨x,y,z,e⟩|⟨x,y,z,e⟩
  · have eq : p = Bary.at₀ := by cases p; unfold Bary.at₀; congr
    rw [eq,fit₀,fit₀,fit₀]
    exact (h₀ e).1
  · have eq : p = Bary.at₁ := by cases p; unfold Bary.at₁; congr
    rw [eq,fit₁,fit₁,fit₁]
    exact (h₁ e).1
  · have eq : p = Bary.at₂ := by cases p; unfold Bary.at₂; congr
    rw [eq,fit₂,fit₂,fit₂]
    exact (h₂ e).1

end Line

/-- A triangle of phase data, with all three rows sharing barycentric
    coordinates. We check all eight bits, including redundant choices
    when one of the slopes is zero. -/
structure Tile where
  a : Row
  b : Row
  c : Row

namespace Tile

def choices (r : Tile) (i j k : Bool) :=
  Line.verify ⟨r.a,i⟩ ⟨r.b,j⟩ ⟨r.c,k⟩

def both (f : Bool → Bool) := f false && f true

def verify (r : Tile) : Bool :=
  r.a.ready && r.b.ready && r.c.ready &&
    r.a.regular r.b r.c && r.b.regular r.c r.a && r.c.regular r.a r.b &&
    both (fun i => both (fun j => both (r.choices i j)))

private theorem both_true {f : Bool → Bool} (h : both f = true) (i : Bool) : f i = true := by
  rw [both,Bool.and_eq_true] at h
  cases i
  · exact h.1
  · exact h.2

private theorem in_angle {r : Row} {p : Bary} (hr : r.ready = true) (h : p.ok)
    (hx : 0 < (r.pose p).x) (i : Bool) : (r.fit p i).angles := by
  have ht := (Row.sound hr h i).2
  have hu : (r.n:ℝ) ≤ 4 := by exact_mod_cast ht.1
  exact ⟨hx,by linarith [ht.2.2]⟩

theorem sound {r : Tile} {p : Bary} (hv : r.verify = true) (h : p.ok)
    (ha : 0 < (r.a.pose p).x) (hb : 0 < (r.b.pose p).x) (hc : 0 < (r.c.pose p).x) :
    Cert (r.a.pose p) (r.b.pose p) (r.c.pose p) := by
  simp only [verify,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨ra,rb⟩,rc⟩,sa⟩,sb⟩,sc⟩,vc⟩ := hv
  refine ⟨r.a.rho p,r.b.rho p,r.c.rho p,(Row.sound ra h false).1.2,
    (Row.sound rb h false).1.2,(Row.sound rc h false).1.2,?_⟩
  intro i j k
  have e := both_true (both_true (both_true vc i) j) k
  have good := Line.verify_sound (a:=⟨r.a,i⟩) (b:=⟨r.b,j⟩) (c:=⟨r.c,k⟩) ra rb rc e h
  obtain ⟨va,ta⟩ := Row.sound ra h i
  obtain ⟨vb,tb⟩ := Row.sound rb h j
  obtain ⟨vc,tc⟩ := Row.sound rc h k
  have a := Fit.below_le (in_angle ra h ha i) vb vc ta (Row.regular_sound rb rc sa h i j k)
  have b := Fit.below_le (in_angle rb h hb j) vc va tb (Row.regular_sound rc ra sb h j k i)
  have c := Fit.below_le (in_angle rc h hc k) va vb tc (Row.regular_sound ra rb sc h k i j)
  have low : Fit.lowerPoly (r.a.fit p i) (r.b.fit p j) (r.c.fit p k) r.a.n r.b.n r.c.n ≤
      Fit.excess (r.a.fit p i) (r.b.fit p j) (r.c.fit p k) :=
    add_le_add (add_le_add (add_le_add le_rfl a) b) c
  exact ⟨good.1.trans low,fun le => good.2 (low.trans le)⟩

end Tile
end
end Heptagon.ShortEdge
