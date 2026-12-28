module

public import KernelH.Rows
public import KernelH.Digits

@[expose] public section

/- Homogenization of the lower bound. Each expression carries its degree
   in its type. S is the sum of the three barycentric variables. -/
namespace Heptagon.ShortEdge
noncomputable section
open Coeff

structure Line where
  r : Row
  i : Bool

namespace Line

def fit (a : Line) (p : Bary) := a.r.fit p a.i
def S := Expr.a + Expr.b + Expr.c
def N (n : ℕ) : Expr 0 := Expr.atom ⟨n,0,0,0,n,by simp⟩
def Z : ℤ → Expr 0
  | .ofNat n => N n
  | .negSucc n => -N (n+1)

def half : Expr 0 := .atom ⟨50000000000,0,0,1,1/2,by norm_num [Coeff.scale]⟩
def sign (g : Bool) := if g then N 1 else -N 1
def B₁ (b : Bool) := if b then N 1 else N 0
def eta := N 1-atU
def bet := atT*atV
def derivT (n : ℕ) := atT*(N 1+atanN n*atanN n)*half

def az (a : Line) :=
  Expr.a * Z a.r.a.z + Expr.b * Z a.r.b.z + Expr.c * Z a.r.c.z
def aw (a : Line) :=
  Expr.a * N a.r.a.wt + Expr.b * N a.r.b.wt + Expr.c * N a.r.c.wt
def aq (a : Line) :=
  Expr.a * N a.r.a.q + Expr.b * N a.r.b.q + Expr.c * N a.r.c.q
def ar (a : Line) :=
  (Expr.a * N a.r.a.r + Expr.b * N a.r.b.r + Expr.c * N a.r.c.r)*half
def active (a : Line) := B₁ a.i * a.ar
def shift (a : Line) := atC*sign a.r.g*a.active
def aff (a : Line) := atC*atV*
  (a.aw * (S*half-S*B₁ a.i-a.az*half*half) + a.active*(S*half-a.az))
def low (a : Line) :=
  S*S*N 2*atU+S*eta*a.aw+(bet-eta)*a.aw*(S-a.aw)
def err (a : Line) := (N 2*eta-bet)*a.aw*(S-a.aw)
def d₀ (a : Line) := a.low-N 2*S*a.shift
def u₀ (a : Line) := a.low+N 2*S*a.shift
def tangent (a : Line) : Expr 3 :=
  let n := a.r.n
  let q := a.aq
  let p := S-q
  let y := atanN n
  let z := atanN (n+1)
  (p*y+q*z)*S*S + q*p*(p*(derivT n-z+y)+q*(z-y-derivT (n+1)))

def cotangent (a : Line) : Expr 2 :=
  let n := a.r.n
  let q := a.aq
  let p := S-q
  let y := atanN (7-n)
  let z := atanN (6-n)
  (q*z+p*y)*S + p*q*(derivT (6-n)-y+z)

def gapBound (b c : Line) : Expr 4 :=
  (b.d₀-c.u₀)*(b.d₀-c.u₀)+(b.err+c.err)*(N 2*eta*S+N 4*atC*(b.active+c.active))*S

def negPart (a b c : Line) : Expr 7 :=
  if a.r.n = 0 then atTwoDiv*(bet*bet*(a.aq-c.ar)+N 4*atC*atC*c.active)*S*S*S*S*S*S
  else a.cotangent*(gapBound b c)*S

def piece (a b c : Line) : Expr 7 :=
  a.tangent*(b.d₀+c.u₀)*(b.d₀+c.u₀) - negPart a b c

def poly (a b c : Line) : Expr 7 :=
  N 16*(a.aff+b.aff+c.aff-S*S*atA)*S*S*S*S*S +
  piece a b c + piece b c a + piece c a b

section Evaluation
variable {p : Bary} {a b c : Line}

private def E (p : Bary) {d : ℕ} (e : Expr d) := e.eval p.a p.b p.c

/- These specializations let simp match the reduced degrees. -/
@[local simp] private theorem eval_mul00 (p : Bary) (s : Expr 0) (r : Expr 0) :
    E p (s*r : Expr 0) = E p s * E p r := rfl
@[local simp] private theorem eval_mul10 (p : Bary) (s : Expr 1) (r : Expr 0) :
    E p (s*r : Expr 1) = E p s * E p r := rfl
@[local simp] private theorem eval_mul01 (p : Bary) (s : Expr 0) (r : Expr 1) :
    E p (s*r : Expr 1) = E p s * E p r := rfl
@[local simp] private theorem eval_mul11 (p : Bary) (s : Expr 1) (r : Expr 1) :
    E p (s*r : Expr 2) = E p s * E p r := rfl
@[local simp] private theorem eval_mul02 (p : Bary) (s : Expr 0) (r : Expr 2) :
    E p (s*r : Expr 2) = E p s * E p r := rfl
@[local simp] private theorem eval_mul20 (p : Bary) (s : Expr 2) (r : Expr 0) :
    E p (s*r : Expr 2) = E p s * E p r := rfl
@[local simp] private theorem eval_mul21 (p : Bary) (s : Expr 2) (r : Expr 1) :
    E p (s*r : Expr 3) = E p s * E p r := rfl
@[local simp] private theorem eval_mul12 (p : Bary) (s : Expr 1) (r : Expr 2) :
    E p (s*r : Expr 3) = E p s * E p r := rfl
@[local simp] private theorem eval_mul22 (p : Bary) (s : Expr 2) (r : Expr 2) :
    E p (s*r : Expr 4) = E p s * E p r := rfl
@[local simp] private theorem eval_mul31 (p : Bary) (s : Expr 3) (r : Expr 1) :
    E p (s*r : Expr 4) = E p s * E p r := rfl
@[local simp] private theorem eval_mul32 (p : Bary) (s : Expr 3) (r : Expr 2) :
    E p (s*r : Expr 5) = E p s * E p r := rfl
@[local simp] private theorem eval_mul41 (p : Bary) (s : Expr 4) (r : Expr 1) :
    E p (s*r : Expr 5) = E p s * E p r := rfl
@[local simp] private theorem eval_mul51 (p : Bary) (s : Expr 5) (r : Expr 1) :
    E p (s*r : Expr 6) = E p s * E p r := rfl
@[local simp] private theorem eval_mul61 (p : Bary) (s : Expr 6) (r : Expr 1) :
    E p (s*r : Expr 7) = E p s * E p r := rfl
@[local simp] private theorem eval_mul52 (p : Bary) (s : Expr 5) (r : Expr 2) :
    E p (s*r : Expr 7) = E p s * E p r := rfl
@[local simp] private theorem eval_mul24 (p : Bary) (s : Expr 2) (r : Expr 4) :
    E p (s*r : Expr 6) = E p s * E p r := rfl
@[local simp] private theorem eval_add {d} (p : Bary) (s r : Expr d) :
    E p (s+r) = E p s + E p r := rfl
@[local simp] private theorem eval_sub {d} (p : Bary) (s r : Expr d) :
    E p (s-r) = E p s - E p r := by rw [sub_eq_add_neg]; rfl
@[local simp] private theorem eval_neg {d} (p : Bary) (s : Expr d) :
    E p (-s) = - E p s := rfl
@[local simp] private theorem eval_a (p : Bary) : E p Expr.a = p.a := rfl
@[local simp] private theorem eval_b (p : Bary) : E p Expr.b = p.b := rfl
@[local simp] private theorem eval_c (p : Bary) : E p Expr.c = p.c := rfl
@[local simp] private theorem eval_N (p : Bary) (n : ℕ) : E p (N n) = n := rfl
@[local simp] private theorem eval_Z (p : Bary) (n : ℤ) : E p (Z n) = n := by
  cases n <;> simp [Z]
@[local simp] private theorem eval_half (p : Bary) : E p half = 1/2 := rfl
@[local simp] private theorem eval_C (p : Bary) : E p atC = C := rfl
@[local simp] private theorem eval_A (p : Bary) : E p atA = critical := rfl
@[local simp] private theorem eval_T (p : Bary) : E p atT = t := rfl
@[local simp] private theorem eval_U (p : Bary) : E p atU = u := rfl
@[local simp] private theorem eval_V (p : Bary) : E p atV = v := rfl
@[local simp] private theorem eval_Two (p : Bary) : E p atTwoDiv = 2/t := rfl
@[local simp] private theorem eval_eta (p : Bary) : E p eta = η := by simp [eta,η]
@[local simp] private theorem eval_bet (p : Bary) : E p bet = β := rfl
@[local simp] private theorem eval_sign (p : Bary) (g : Bool) : E p (sign g) = sg g := by
  cases g <;> simp [sign,sg]
@[local simp] private theorem eval_B (p : Bary) (i : Bool) : E p (B₁ i) = bit i := by
  cases i <;> simp [B₁,bit]
private theorem eval_S (h : p.ok) : E p S = 1 := h.2.2.2

private theorem eval_tan (p : Bary) {n : ℕ} (hn : n ≤ 6) :
    E p (atanN n) = T (n:ℝ) := by
  change T (min n 6 : ℕ) = _
  rw [min_eq_left hn]

private theorem eval_deriv (p : Bary) {n : ℕ} (hn : n ≤ 6) :
    E p (derivT n) = slope (T (n:ℝ)) := by
  simp [derivT,eval_tan p hn,slope]
  ring

private theorem eval_z (p : Bary) (a : Line) : E p a.az = (a.fit p).p.z := by simp [az,fit,Row.fit,Row.pose,Row.z,Bary.lin]
private theorem eval_q (p : Bary) (a : Line) : E p a.aq = a.r.q p := rfl
private theorem eval_w (h : p.ok) (ha : a.r.ready = true) :
    E p a.aw = w (a.fit p).p.z := Row.wt_eq ha h
private theorem eval_r (p : Bary) (a : Line) : E p a.ar = (a.fit p).ρ := by
  simp [ar,fit,Row.fit,Row.rho,Bary.lin]
  ring
private theorem eval_act (p : Bary) (a : Line) : E p a.active = (a.fit p).act := by
  simp [active,eval_r,Fit.act,show (a.fit p).b = a.i from rfl]
private theorem eval_shift (p : Bary) (a : Line) : E p a.shift = (a.fit p).k := by
  simp [shift,eval_act,Fit.k,show (a.fit p).p.g = a.r.g from rfl]

private theorem eval_aff (h : p.ok) (ha : a.r.ready = true) :
    E p a.aff = (a.fit p).f := by
  simp [aff,eval_w h ha,eval_z,eval_act,eval_S h,Fit.f,show (a.fit p).b = a.i from rfl]
  ring_nf; simp

private theorem eval_low (h : p.ok) (ha : a.r.ready = true) :
    E p a.low = H (w (a.fit p).p.z) := by
  simp [low,eval_w h ha,eval_S h,H,m]

private theorem eval_err (h : p.ok) (ha : a.r.ready = true) :
    E p a.err = Δ (w (a.fit p).p.z) := by
  simp [err,eval_w h ha,eval_S h,Δ]

private theorem eval_d (h : p.ok) (ha : a.r.ready = true) :
    E p a.d₀ = (a.fit p).lowD := by
  simp [d₀,eval_low h ha,eval_S h,eval_shift,Fit.lowD]

private theorem eval_u (h : p.ok) (ha : a.r.ready = true) :
    E p a.u₀ = (a.fit p).lowU := by
  simp [u₀,eval_low h ha,eval_S h,eval_shift,Fit.lowU]

private theorem eval_tangent (h : p.ok) (ha : a.r.ready = true) :
    E p a.tangent = Tlo a.r.n ((a.fit p).p.x-a.r.n) := by
  have h₀ := (Row.sound ha h a.i).2.1
  have hn : a.r.n ≤ 6 := by omega
  have hm : a.r.n+1 ≤ 6 := by omega
  have hx : (a.fit p).p.x-a.r.n = a.r.q p := add_sub_cancel_left _ _
  simp [tangent,eval_q,eval_S h,eval_tan p hn,eval_tan p hm,eval_deriv p hn,
    eval_deriv p hm,hx,Tlo,cpol]

private theorem eval_cotangent (h : p.ok) (ha : a.r.ready = true) (hn : a.r.n ≠ 0) :
    E p a.cotangent = Lhi a.r.n ((a.fit p).p.x-a.r.n) := by
  have h₀ := (Row.sound ha h a.i).2.1
  have h6 : 6-a.r.n ≤ 6 := by omega
  have h7 : 7-a.r.n ≤ 6 := by omega
  have hx : (a.fit p).p.x-a.r.n = a.r.q p := add_sub_cancel_left _ _
  have ht : ((6-a.r.n:ℕ):ℝ) = 7-((a.r.n:ℝ)+1) := by
    rw [Nat.cast_sub (by omega)]; norm_num; ring
  have hu : ((7-a.r.n:ℕ):ℝ) = 7-(a.r.n:ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  simp [cotangent,eval_q,eval_S h,eval_tan p h6,eval_tan p h7,eval_deriv p h6,hx,Lhi,
    qpol,L,ht,hu]

private theorem eval_gap (h : p.ok) (hb : b.r.ready = true) (hc : c.r.ready = true) :
    E p (gapBound b c) = Fit.Rbound (b.fit p) (c.fit p) := by
  simp [gapBound,eval_S h,eval_d h hb,eval_u h hc,eval_err h hb,eval_err h hc,eval_act,Fit.Rbound]
  ring

private theorem eval_piece (h : p.ok) (ha : a.r.ready = true) (hb : b.r.ready = true)
    (hc : c.r.ready = true) :
    E p (piece a b c) = Fit.below (a.fit p) (b.fit p) (c.fit p) a.r.n := by
  by_cases hn : a.r.n = 0
  · have hx : (a.fit p).p.x = a.r.q p := by
      change (a.r.n:ℝ)+a.r.q p = _
      rw [hn,Nat.cast_zero,zero_add]
    simp [piece,negPart,eval_tangent h ha,eval_d h hb,eval_u h hc,Fit.below,
      hn,eval_q,eval_S h,eval_r,eval_act,hx]
    ring
  · simp [piece,negPart,eval_tangent h ha,eval_d h hb,eval_u h hc,Fit.below,
      hn,eval_gap h hb hc,eval_cotangent h ha hn,eval_S h]
    ring

theorem eval_poly (h : p.ok) (ha : a.r.ready = true) (hb : b.r.ready = true)
    (hc : c.r.ready = true) : (poly a b c).eval p.a p.b p.c =
    Fit.lowerPoly (a.fit p) (b.fit p) (c.fit p) a.r.n b.r.n c.r.n := by
  change E p (poly a b c) = _
  simp [poly,eval_aff h ha,eval_aff h hb,eval_aff h hc,eval_piece h ha hb hc,
    eval_piece h hb hc ha,eval_piece h hc ha hb,eval_S h,Fit.lowerPoly]

end Evaluation
end Line
end
end Heptagon.ShortEdge
