module

public import KernelH.Certificate

@[expose] public section

/- The sign test used by the geometric proof allows redundant choices
   of a zero slope. Here we also certify the numerical margins and
   counts using the smaller convention in the coefficient table. -/
namespace Heptagon.Coeff.Packet
noncomputable section

def above (s : Packet) (b i : ℕ) : Bool :=
  100000*(digit s.n i + digit s.e i) + b*scale^s.w < 100000*digit s.p i

def below (s : Packet) (b i : ℕ) : Bool :=
  100000*(digit s.p i + digit s.e i) < 100000*digit s.n i + b*scale^s.w

variable {s : Packet} {i b : ℕ} {x : ℝ}

theorem Near.lower (h : s.Near i x) (hv : s.above b i = true) :
    (b:ℝ)/100000 < x := by
  have pos : 0 < (scale:ℝ) := by unfold scale; positivity
  rw [above,decide_eq_true_eq] at hv
  have hs := (Nat.cast_lt (α:=ℝ)).mpr hv
  push_cast at hs
  apply lt_of_mul_lt_mul_right _ (pow_pos pos s.w).le
  linarith only [hs,(abs_le.mp h).1]

theorem Near.upper (h : s.Near i x) (hv : s.below b i = true) :
    x < (b:ℝ)/100000 := by
  have pos : 0 < (scale:ℝ) := by unfold scale; positivity
  rw [below,decide_eq_true_eq] at hv
  have hs := (Nat.cast_lt (α:=ℝ)).mpr hv
  push_cast at hs
  apply lt_of_mul_lt_mul_right _ (pow_pos pos s.w).le
  linarith only [hs,(abs_le.mp h).2]

end
end Heptagon.Coeff.Packet

namespace Heptagon.ShortEdge.Table
noncomputable section
open Coeff Finset

def indices := (List.range 57).filter (fun i => i%8+i/8 ≤ 7)
theorem size : indices.length = 36 := by decide +kernel
theorem valid (i : ℕ) : i ∈ indices ↔ i%8+i/8 ≤ 7 := by
  simp [indices]
  omega

def bits (a : Row) : List Bool :=
  if a.a.r+a.b.r+a.c.r = 0 then [true] else [false,true]

structure Entry where
  a : Line
  b : Line
  c : Line
  cutoff : ℕ

def entries (w : ℕ) (r : Tile) : List Entry :=
  (bits r.a).flatMap fun i => (bits r.b).flatMap fun j =>
    (bits r.c).map fun k => ⟨⟨r.a,i⟩,⟨r.b,j⟩,⟨r.c,k⟩,w⟩

namespace Entry

def poly (e : Entry) := Line.poly e.a e.b e.c

def atVertex (e : Entry) (r : Row → Node) :=
  Sample.model (e.a.sample r) (e.b.sample r) (e.c.sample r)

def zero (e : Entry) (i : ℕ) : Bool :=
  (i = 7 && e.atVertex Row.a) || (i = 56 && e.atVertex Row.b) || (i = 0 && e.atVertex Row.c)

def check (e : Entry) : Bool :=
  let z := e.poly.pack
  e.a.r.ready && e.b.r.ready && e.c.r.ready && z.check && 3000 ≤ e.cutoff &&
    indices.all (fun i => e.zero i || z.above e.cutoff i)

def identified (e : Entry) (i : ℕ) :=
  ∃ p : Bary, ((i = 7 ∧ p = Bary.at₀) ∨ (i = 56 ∧ p = Bary.at₁) ∨ (i = 0 ∧ p = Bary.at₂)) ∧
    Fit.model (e.a.fit p) (e.b.fit p) (e.c.fit p)

def expands (e : Entry) (a : ℕ → ℝ) :=
  (∀ x y z, e.poly.eval x y z = ∑ i ∈ range 57, a i * weight i x y z) ∧
  (∀ i, i ∉ indices → a i = 0) ∧
  (∀ i, e.poly.pack.Near i (a i)) ∧
  (∀ i ∈ indices, if e.zero i then a i = 0 ∧ e.identified i
    else (e.cutoff:ℝ)/100000 < a i ∧ 3/100 < a i)

theorem sound {e : Entry} (h : e.check = true) : ∃ a, e.expands a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hh⟩,bound⟩,hv⟩ := h
  obtain ⟨a,he,hp,h₀,ea,eb,ec⟩ := decompose e.poly hh
  refine ⟨a,he,fun i hi => h₀ _ (by rw [valid] at hi; omega),hp,?_⟩
  intro i hi
  split
  next hz =>
    simp only [zero,atVertex,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hz
    rcases hz with (⟨rfl,h⟩|⟨rfl,h⟩)|⟨rfl,h⟩
    · have v := Line.eval_poly Bary.ok₀ ha hb hc
      rw [Line.fit₀,Line.fit₀,Line.fit₀] at v
      have m := Sample.model_sound h
      refine ⟨ea.symm.trans (v.trans m.2),Bary.at₀,.inl ⟨rfl,rfl⟩,?_⟩
      rw [Line.fit₀,Line.fit₀,Line.fit₀]; exact m.1
    · have v := Line.eval_poly Bary.ok₁ ha hb hc
      rw [Line.fit₁,Line.fit₁,Line.fit₁] at v
      have m := Sample.model_sound h
      refine ⟨eb.symm.trans (v.trans m.2),Bary.at₁,.inr (.inl ⟨rfl,rfl⟩),?_⟩
      rw [Line.fit₁,Line.fit₁,Line.fit₁]; exact m.1
    · have v := Line.eval_poly Bary.ok₂ ha hb hc
      rw [Line.fit₂,Line.fit₂,Line.fit₂] at v
      have m := Sample.model_sound h
      refine ⟨ec.symm.trans (v.trans m.2),Bary.at₂,.inr (.inr ⟨rfl,rfl⟩),?_⟩
      rw [Line.fit₂,Line.fit₂,Line.fit₂]; exact m.1
  next hz =>
    have h₁ := (hp i).lower ((Bool.or_eq_true _ _).mp (hv i hi) |>.resolve_left hz)
    have h₂ : (3000:ℝ) ≤ e.cutoff := by exact_mod_cast bound
    exact ⟨h₁,by linarith⟩

end Entry
end
end Heptagon.ShortEdge.Table
