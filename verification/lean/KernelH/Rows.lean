module

public import KernelH.Model

@[expose] public section

/- The three nodes of each row give the data on one edge at the
   vertices of a phase triangle. The second coordinate q is the
   increment above the integral minimum n of x. The third is twice ρ. -/
namespace Heptagon.ShortEdge
noncomputable section
open Set

structure Node where
  z : ℤ
  q : ℕ
  r : ℕ

structure Row where
  g : Bool
  n : ℕ
  a : Node
  b : Node
  c : Node

structure Bary where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Bary
def ok (p : Bary) := 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ p.a + p.b + p.c = 1
def at₀ : Bary := ⟨1,0,0⟩
def at₁ : Bary := ⟨0,1,0⟩
def at₂ : Bary := ⟨0,0,1⟩
theorem ok₀ : at₀.ok := by norm_num [ok,at₀]
theorem ok₁ : at₁.ok := by norm_num [ok,at₁]
theorem ok₂ : at₂.ok := by norm_num [ok,at₂]

def lin (p : Bary) (x y z : ℝ) := p.a*x + p.b*y + p.c*z
theorem const {p : Bary} (h : p.ok) (x : ℝ) : p.lin x x x = x := by
  unfold lin
  linarith only [congrArg (fun t => t*x) h.2.2.2]
theorem ok.mono {p : Bary} (h : p.ok) {x y z x' y' z' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    p.lin x y z ≤ p.lin x' y' z' := add_le_add
  (add_le_add (mul_le_mul_of_nonneg_left hx h.1) (mul_le_mul_of_nonneg_left hy h.2.1))
  (mul_le_mul_of_nonneg_left hz h.2.2.1)

theorem ok.nneg {p : Bary} (h : p.ok) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ p.lin x y z := (const h _).ge.trans (h.mono hx hy hz)
theorem ok.npos {p : Bary} (h : p.ok) {x y z : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (hz : z ≤ 0) :
    p.lin x y z ≤ 0 := (h.mono hx hy hz).trans_eq (const h _)
theorem ok.one {p : Bary} (h : p.ok) {x y z : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    p.lin x y z ≤ 1 := (h.mono hx hy hz).trans_eq (const h _)

end Bary

namespace Node
def wt (a : Node) := 1-a.z.natAbs
def ok (a : Node) : Bool := a.z.natAbs ≤ 1 && a.q ≤ 1 && a.r ≤ 2*a.wt
def special (a b c : Node) : Bool :=
  b.r = 0 && 2*((b.wt:ℤ)-c.wt) ≤ 2*(a.q:ℤ)-c.r && 2*((c.wt:ℤ)-b.wt) ≤ 2*(a.q:ℤ)-c.r

theorem sound {a : Node} (h : a.ok = true) :
    |(a.z:ℝ)| ≤ 1 ∧ (a.q:ℝ) ≤ 1 ∧ (a.r:ℝ)/2 ≤ a.wt ∧ (a.wt:ℝ) = 1-|(a.z:ℝ)| := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : (a.z.natAbs:ℝ) = |(a.z:ℝ)| := by simp
  rw [← he]
  have h₁ : (a.z.natAbs:ℝ) ≤ 1 := by exact_mod_cast h.1.1
  have h₂ : (a.q:ℝ) ≤ 1 := by exact_mod_cast h.1.2
  have h₃ : (a.r:ℝ) ≤ 2*a.wt := by exact_mod_cast h.2
  refine ⟨h₁,h₂,by linarith,?_⟩
  unfold wt
  rw [Nat.cast_sub h.1.1,Nat.cast_one]

theorem special_sound {a b c : Node} (h : special a b c = true) :
    (b.r:ℝ)/2 = 0 ∧ |(b.wt:ℝ) - c.wt| ≤ a.q - (c.r:ℝ)/2 := by
  simp only [special,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : 2*((b.wt:ℝ)-c.wt) ≤ 2*(a.q:ℝ)-c.r := by exact_mod_cast h.1.2
  have h₂ : 2*((c.wt:ℝ)-b.wt) ≤ 2*(a.q:ℝ)-c.r := by exact_mod_cast h.2
  exact ⟨by simp [h.1.1],abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Node

namespace Row
def ready (r : Row) : Bool := r.n ≤ 4 && r.a.ok && r.b.ok && r.c.ok &&
  ((r.a.z ≤ 0 && r.b.z ≤ 0 && r.c.z ≤ 0) || (0 ≤ r.a.z && 0 ≤ r.b.z && 0 ≤ r.c.z))
def regular (r s u : Row) : Bool := r.n != 0 ||
  (Node.special r.a s.a u.a && Node.special r.b s.b u.b && Node.special r.c s.c u.c)

def z (r : Row) (p : Bary) := p.lin r.a.z r.b.z r.c.z
def q (r : Row) (p : Bary) := p.lin r.a.q r.b.q r.c.q
def wt (r : Row) (p : Bary) := p.lin r.a.wt r.b.wt r.c.wt
def rho (r : Row) (p : Bary) := p.lin (r.a.r/2) (r.b.r/2) (r.c.r/2)
def pose (r : Row) (p : Bary) : Pose := ⟨r.g,r.z p,r.n+r.q p⟩
def fit (r : Row) (p : Bary) (i : Bool) : Fit := ⟨r.pose p,r.rho p,i⟩

variable {r s u : Row} {p : Bary}

theorem wt_eq (hr : r.ready = true) (h : p.ok) : r.wt p = w (r.z p) := by
  simp only [ready,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hr
  have ha := (Node.sound hr.1.1.1.2).2.2.2
  have hb := (Node.sound hr.1.1.2).2.2.2
  have hc := (Node.sound hr.1.2).2.2.2
  rw [wt,ha,hb,hc,w,z]
  rcases hr.2 with hh|hh
  · have h₁ : (r.a.z:ℝ) ≤ 0 := by exact_mod_cast hh.1.1
    have h₂ : (r.b.z:ℝ) ≤ 0 := by exact_mod_cast hh.1.2
    have h₃ : (r.c.z:ℝ) ≤ 0 := by exact_mod_cast hh.2
    rw [abs_of_nonpos h₁,abs_of_nonpos h₂,abs_of_nonpos h₃,abs_of_nonpos (h.npos h₁ h₂ h₃)]
    unfold Bary.lin
    linarith only [h.2.2.2]
  · have h₁ : 0 ≤ (r.a.z:ℝ) := by exact_mod_cast hh.1.1
    have h₂ : 0 ≤ (r.b.z:ℝ) := by exact_mod_cast hh.1.2
    have h₃ : 0 ≤ (r.c.z:ℝ) := by exact_mod_cast hh.2
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂,abs_of_nonneg h₃,abs_of_nonneg (h.nneg h₁ h₂ h₃)]
    unfold Bary.lin
    linarith only [h.2.2.2]

theorem sound (hr : r.ready = true) (h : p.ok) (i : Bool) :
    (r.fit p i).valid ∧ (r.fit p i).span r.n := by
  have hw := wt_eq hr h
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  have ha := Node.sound hr.1.1.1.2
  have hb := Node.sound hr.1.1.2
  have hc := Node.sound hr.1.2
  have hw' : 0 ≤ r.wt p := h.nneg (by positivity) (by positivity) (by positivity)
  rw [hw,w] at hw'
  simp only [Fit.valid,Fit.span,fit,pose,add_sub_cancel_left]
  exact ⟨⟨by linarith,h.nneg (by positivity) (by positivity) (by positivity),
      (h.mono ha.2.2.1 hb.2.2.1 hc.2.2.1).trans_eq hw⟩,
    hr.1.1.1.1,⟨h.nneg (by positivity) (by positivity) (by positivity),h.one ha.2.1 hb.2.1 hc.2.1⟩⟩

theorem regular_sound (hs : s.ready = true) (hu : u.ready = true)
    (hr : regular r s u = true) (h : p.ok) (i j k : Bool) (hn : r.n = 0) :
    Fit.singular (r.fit p i) (s.fit p j) (u.fit p k) := by
  simp only [regular,hn,bne_self_eq_false,Bool.and_eq_true,Bool.false_or] at hr
  obtain ⟨ea,ha⟩ := Node.special_sound hr.1.1
  obtain ⟨eb,hb⟩ := Node.special_sound hr.1.2
  obtain ⟨ec,hc⟩ := Node.special_sound hr.2
  have lo := h.mono (abs_le.mp ha).1 (abs_le.mp hb).1 (abs_le.mp hc).1
  have hi := h.mono (abs_le.mp ha).2 (abs_le.mp hb).2 (abs_le.mp hc).2
  simp only [Fit.singular,fit,pose,← wt_eq hs h,← wt_eq hu h,hn,Nat.cast_zero,zero_add]
  constructor
  · rw [rho,ea,eb,ec,Bary.const h]
  unfold wt q rho
  unfold Bary.lin at lo hi ⊢
  rw [abs_le]
  constructor <;> linarith

end Row
end
end Heptagon.ShortEdge
