module

public import KernelH.Pack

@[expose] public section

/- Expansion into individual signed terms. Summands with identical
   exponents are collected only after all multiplications. This lets us
   use ordinary natural addition and multiplication for the packets. -/
namespace Heptagon.Coeff
noncomputable section
open Finset

structure Term where
  i : ℕ
  j : ℕ
  p : ℕ
  n : ℕ
  e : ℕ
  v : ℝ

namespace Term
def idx (r : Term) := r.i + 8*r.j
def mass (r : Term) := r.p+r.n+r.e
def ok (r : Term) (d w : ℕ) : Prop :=
  r.i+r.j ≤ d ∧ |r.v*(scale:ℝ)^w - (r.p:ℝ) + (r.n:ℝ)| ≤ (r.e:ℝ)
def atPoint (r : Term) (d : ℕ) (x y z : ℝ) :=
  r.v * x^r.i * y^r.j * z^(d-(r.i+r.j))

def neg (r : Term) : Term := ⟨r.i,r.j,r.n,r.p,r.e,-r.v⟩
def shift (r : Term) (k : ℕ) : Term :=
  ⟨r.i,r.j,r.p*scale^k,r.n*scale^k,r.e*scale^k,r.v⟩
def mul (r s : Term) : Term :=
  ⟨r.i+s.i,r.j+s.j,r.p*s.p+r.n*s.n,r.p*s.n+r.n*s.p,
    r.e*s.mass+(r.p+r.n)*s.e,r.v*s.v⟩

variable {r s : Term} {d d' w w' : ℕ}

theorem ok.neg (h : r.ok d w) : r.neg.ok d w := by
  refine ⟨h.1,?_⟩
  simp only [Term.neg,show -r.v*(scale:ℝ)^w - (r.n:ℝ) + (r.p:ℝ) =
    -(r.v*(scale:ℝ)^w - (r.p:ℝ) + (r.n:ℝ)) by ring,abs_neg]
  exact h.2

theorem ok.shift (h : r.ok d w) (k : ℕ) : (r.shift k).ok d (w+k) := by
  refine ⟨h.1,?_⟩
  have hb := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ (scale:ℝ)^k by positivity)
  simp only [Term.shift,Nat.cast_mul,Nat.cast_pow,pow_add]
  rw [show r.v*((scale:ℝ)^w*scale^k)-r.p*(scale:ℝ)^k+r.n*(scale:ℝ)^k =
      (r.v*(scale:ℝ)^w-r.p+r.n)*scale^k by ring,
    abs_mul,abs_of_nonneg (show 0 ≤ (scale:ℝ)^k by positivity)]
  exact hb

theorem ok.mul (hr : r.ok d w) (hs : s.ok d' w') : (r.mul s).ok (d+d') (w+w') := by
  have hr' := hr.1
  have hs' := hs.1
  refine ⟨by simp only [Term.mul]; omega,?_⟩
  have hm : |s.v*(scale:ℝ)^w'| ≤ (s.mass:ℝ) := by
    have h := abs_le.mp hs.2
    rw [abs_le,mass]
    push_cast
    constructor <;> linarith
  have hn : |(r.p:ℝ)-r.n| ≤ (r.p:ℝ)+r.n := by rw [abs_le]; constructor <;> linarith
  let a := (r.v*(scale:ℝ)^w-r.p+r.n)*(s.v*(scale:ℝ)^w')
  let b := ((r.p:ℝ)-r.n)*(s.v*(scale:ℝ)^w'-s.p+s.n)
  have ha : |a| ≤ (r.e:ℝ)*s.mass := by
    rw [show a = _ from rfl,abs_mul]
    exact mul_le_mul hr.2 hm (abs_nonneg _) (Nat.cast_nonneg _)
  have hb : |b| ≤ ((r.p:ℝ)+r.n)*s.e := by
    unfold b
    rw [abs_mul]
    exact mul_le_mul hn hs.2 (abs_nonneg _) (by positivity)
  simp only [Term.mul,Nat.cast_mul,Nat.cast_add,pow_add]
  convert (abs_add_le a b).trans (add_le_add ha hb) using 2
  unfold a b
  ring

theorem point_mul (hr : r.ok d w) (hs : s.ok d' w') (x y z : ℝ) :
    (r.mul s).atPoint (d+d') x y z = r.atPoint d x y z * s.atPoint d' x y z := by
  have hr' := hr.1
  have hs' := hs.1
  simp only [atPoint,mul,show d+d'-(r.i+s.i+(r.j+s.j)) = d-(r.i+r.j)+(d'-(s.i+s.j))
    by omega,pow_add]
  ring

end Term

/-- A packed polynomial has an ordinary real expansion, with possibly
    repeated monomials and coefficient enclosures in a common denominator. -/
def Represents (d : ℕ) (s : Packet) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (q : α → Term),
  (∀ i, (q i).ok d s.w) ∧
  s.p = ∑ i, (q i).p * B^(q i).idx ∧
  s.n = ∑ i, (q i).n * B^(q i).idx ∧
  s.e = ∑ i, (q i).e * B^(q i).idx ∧
  s.bound = ∑ i, (q i).mass ∧
  ∀ x y z, f x y z = ∑ i, (q i).atPoint d x y z

namespace Represents
variable {d d' : ℕ} {s t : Packet} {f g : ℝ → ℝ → ℝ → ℝ}

theorem neg (h : Represents d s f) : Represents d s.neg (fun x y z => -f x y z) := by
  obtain ⟨α,fα,q,hq,hp,hn,he,hb,hf⟩ := h
  refine ⟨α,fα,fun i => (q i).neg,fun i => (hq i).neg,hn,hp,he,?_,?_⟩
  · simpa [Packet.neg,Term.neg,Term.mass,add_comm] using hb
  intro x y z
  simp only [Term.atPoint,Term.neg,hf,neg_mul,sum_neg_distrib]

theorem shift (h : Represents d s f) (k : ℕ) : Represents d (s.shift k) f := by
  obtain ⟨α,fα,q,hq,hp,hn,he,hb,hf⟩ := h
  refine ⟨α,fα,fun i => (q i).shift k,fun i => (hq i).shift k,?_,?_,?_,?_,hf⟩
  all_goals
    simp only [Packet.shift,hp,hn,he,hb,sum_mul,Term.shift,Term.idx,Term.mass]
    apply sum_congr rfl
    intro i _
    ring

theorem plus (hs : Represents d s f) (ht : Represents d t g) (hw : s.w = t.w) :
    Represents d (s.plus t) (fun x y z => f x y z + g x y z) := by
  obtain ⟨α,fα,q,hq,hp,hn,he,hb,hf⟩ := hs
  obtain ⟨β,fβ,r,hr,ip,in',ie,ib,ig⟩ := ht
  refine ⟨α ⊕ β,inferInstance,Sum.elim q r,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact hq i
    · change (r i).ok d s.w
      rw [hw]
      exact hr i
  all_goals simp only [Packet.plus,hp,hn,he,hb,hf,ip,in',ie,ib,ig,Fintype.sum_sum_type,Sum.elim_inl,
    Sum.elim_inr,forall_const]

theorem add (hs : Represents d s f) (ht : Represents d t g) :
    Represents d (s.add t) (fun x y z => f x y z + g x y z) := by
  exact (hs.shift _).plus (ht.shift _) (by simp only [Packet.shift]; omega)

private theorem cross {α β R : Type} [Fintype α] [Fintype β] [CommSemiring R]
    (a : α → R) (b : β → R) :
    (∑ i : α × β, a i.1 * b i.2) = (∑ i, a i)*(∑ j, b j) := by
  simp only [Fintype.sum_prod_type,sum_mul,mul_sum]
  exact sum_comm

theorem mul (hs : Represents d s f) (ht : Represents d' t g) :
    Represents (d+d') (s.mul t) (fun x y z => f x y z * g x y z) := by
  obtain ⟨α,fα,q,hq,hp,hn,he,hb,hf⟩ := hs
  obtain ⟨β,fβ,r,hr,ip,in',ie,ib,ig⟩ := ht
  let m : α × β → Term := fun i => (q i.1).mul (r i.2)
  have hx (i : α × β) : B^(m i).idx = B^(q i.1).idx * B^(r i.2).idx := by
    rw [← pow_add]
    congr 1
    simp only [m,Term.idx,Term.mul]
    omega
  refine ⟨α × β,inferInstance,m,fun i => (hq _).mul (hr _),?_,?_,?_,?_,?_⟩
  · simp only [Packet.mul,hp,hn,ip,in',← cross,hx,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [m,Term.mul]
    ring
  · simp only [Packet.mul,hp,hn,ip,in',← cross,hx,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [m,Term.mul]
    ring
  · simp only [Packet.mul,hp,hn,he,ip,in',ie,← sum_add_distrib,← cross,hx]
    apply sum_congr rfl
    intro i _
    simp only [m,Term.mul,Term.mass]
    ring
  · simp only [Packet.mul,hb,ib,← cross]
    apply sum_congr rfl
    intro i _
    simp only [m,Term.mul,Term.mass]
    ring
  intro x y z
  simp only [hf,ig,← cross]
  exact sum_congr rfl fun i _ => (Term.point_mul (hq _) (hr _) x y z).symm
end Represents

theorem Expr.rep {d : ℕ} (s : Expr d) : Represents d s.pack (fun x y z => s.eval x y z) := by
  induction s with
  | atom r =>
    refine ⟨Unit,inferInstance,fun _ => ⟨0,0,r.p,r.n,r.e,r.val⟩,fun _ => ⟨le_rfl,r.valid⟩,
      ?_,?_,?_,?_,?_⟩
    all_goals simp [pack,eval,Term.idx,Term.mass,Packet.atom,Term.atPoint]
  | a =>
    refine ⟨Unit,inferInstance,fun _ => ⟨1,0,1,0,0,1⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [pack,eval,Term.idx,Term.mass,Term.ok,Packet.mono,Term.atPoint]
  | b =>
    refine ⟨Unit,inferInstance,fun _ => ⟨0,1,1,0,0,1⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [pack,eval,Term.idx,Term.mass,Term.ok,Packet.mono,Term.atPoint]
  | c =>
    refine ⟨Unit,inferInstance,fun _ => ⟨0,0,1,0,0,1⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [pack,eval,Term.idx,Term.mass,Term.ok,Packet.mono,Term.atPoint]
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | neg _ h => exact h.neg
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

end
end Heptagon.Coeff
