module

public import Heptagon.Reference

@[expose] public section

/- A kernel-computable representation of homogeneous polynomials. The
   monomial a^i b^j c^(d-i-j) has digit i+8*j in base B. Each interval
   uses a positive part, a negative part and an absolute uncertainty.
   The weight is the exponent of scale in the common denominator. -/

namespace Heptagon.Coeff

def B : ℕ := 2^512
def scale : ℕ := 10^11

structure Packet where
  p : ℕ
  n : ℕ
  e : ℕ
  bound : ℕ
  w : ℕ

namespace Packet

def mono (i j : ℕ) : Packet := ⟨B^(i+8*j),0,0,1,0⟩
def atom (p n e w : ℕ) : Packet := ⟨p,n,e,p+n+e,w⟩

def neg (s : Packet) : Packet := ⟨s.n,s.p,s.e,s.bound,s.w⟩

def shift (s : Packet) (k : ℕ) : Packet :=
  let z := scale^k
  ⟨s.p*z,s.n*z,s.e*z,s.bound*z,s.w+k⟩

def plus (s t : Packet) : Packet :=
  ⟨s.p+t.p,s.n+t.n,s.e+t.e,s.bound+t.bound,s.w⟩

def add (s t : Packet) : Packet :=
  (s.shift (t.w-s.w)).plus (t.shift (s.w-t.w))

def mul (s t : Packet) : Packet :=
  ⟨s.p*t.p+s.n*t.n,s.p*t.n+s.n*t.p,
    s.e*(t.p+t.n+t.e)+(s.p+s.n)*t.e,s.bound*t.bound,s.w+t.w⟩

def digit (p i : ℕ) : ℕ := p / B^i % B

def strict (s : Packet) (i : ℕ) : Bool := digit s.n i + digit s.e i < digit s.p i

def all (s : Packet) : ℕ → Bool
  | 0 => true
  | i+1 => (i = 0 || i = 7 || i = 56 || i%8+i/8 > 7 || s.strict i) && all s i

def check (s : Packet) : Bool := s.bound < B && s.all 57

end Packet

structure Atom where
  p : ℕ
  n : ℕ
  e : ℕ
  w : ℕ
  val : ℝ
  valid : |val*(scale:ℝ)^w - (p:ℝ) + (n:ℝ)| ≤ (e:ℝ)

inductive Expr : ℕ → Type
  | atom (x : Atom) : Expr 0
  | a : Expr 1
  | b : Expr 1
  | c : Expr 1
  | add {d} : Expr d → Expr d → Expr d
  | neg {d} : Expr d → Expr d
  | mul {d f} : Expr d → Expr f → Expr (d+f)

namespace Expr

instance {d} : Add (Expr d) := ⟨Expr.add⟩
instance {d} : Neg (Expr d) := ⟨Expr.neg⟩
instance {d} : Sub (Expr d) := ⟨fun s t => s + -t⟩
instance {d f} : HMul (Expr d) (Expr f) (Expr (d+f)) := ⟨Expr.mul⟩

def pack : {d : ℕ} → Expr d → Packet
  | _, .atom x => Packet.atom x.p x.n x.e x.w
  | _, .a => Packet.mono 1 0
  | _, .b => Packet.mono 0 1
  | _, .c => Packet.mono 0 0
  | _, .add s t => s.pack.add t.pack
  | _, .neg s => s.pack.neg
  | _, .mul s t => s.pack.mul t.pack

noncomputable def eval (x y z : ℝ) : {d : ℕ} → Expr d → ℝ
  | _, .atom u => u.val
  | _, .a => x
  | _, .b => y
  | _, .c => z
  | _, .add s t => s.eval x y z + t.eval x y z
  | _, .neg s => -s.eval x y z
  | _, .mul s t => s.eval x y z * t.eval x y z

end Expr

end Heptagon.Coeff
