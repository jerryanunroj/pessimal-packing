module

public import KernelH.Sensitivity.Samples

@[expose] public section

/- The same degree-seven expression, with the transfer factor r and
the three interpolated slopes as real parameters. All terms other
than those containing these parameters use the original expressions.
Only regular rows (positive minimum angle) enter this calculation. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Coeff Table

structure Datum where
  w : ℝ
  z : ℝ
  bit : ℝ
  sign : ℝ
  low : ℝ
  err : ℝ
  tan : ℝ
  cot : ℝ

def data (a : Line) (x y z : ℝ) : Datum :=
  ⟨a.aw.eval x y z,a.az.eval x y z,(Line.B₁ a.i).eval x y z,
   (Line.sign a.r.g).eval x y z,a.low.eval x y z,a.err.eval x y z,
   a.tangent.eval x y z,a.cotangent.eval x y z⟩

namespace Datum

def aff (a : Datum) (s r ρ : ℝ) :=
  C*v*(a.w*(s*(1/2)-s*a.bit-a.z*r)+(a.bit*ρ)*(s*(1/2)-a.z))

def shift (a : Datum) (ρ : ℝ) := C*a.sign*(a.bit*ρ)
def down (a : Datum) (s ρ : ℝ) := a.low-2*s*a.shift ρ
def up (a : Datum) (s ρ : ℝ) := a.low+2*s*a.shift ρ

def gap (b c : Datum) (s β γ : ℝ) :=
  (b.down s β - c.up s γ)*(b.down s β - c.up s γ) +
  (b.err+c.err)*(2*η*s+4*C*(b.bit*β+c.bit*γ))*s

def piece (a b c : Datum) (s β γ : ℝ) :=
  a.tan*(b.down s β + c.up s γ)*(b.down s β + c.up s γ) - a.cot*(b.gap c s β γ)*s

def full (a b c : Datum) (s r α β γ : ℝ) :=
  16*(a.aff s r α + b.aff s r β + c.aff s r γ-s*s*critical)*s*s*s*s*s +
  piece a b c s β γ + piece b c a s γ α + piece c a b s α β

end Datum

private theorem eval_aff (a : Line) (x y z : ℝ) :
    a.aff.eval x y z = (data a x y z).aff (x+y+z) (1/4) (a.ar.eval x y z) := by
  let d := data a x y z
  let s := x+y+z
  change C*v*(d.w*(s*(1/2)-s*d.bit-d.z*(1/2)*(1/2))+
    (d.bit*a.ar.eval x y z)*(s*(1/2)-d.z)) = d.aff s (1/4) (a.ar.eval x y z)
  rw [show d.z*(1/2)*(1/2) = d.z*(1/4) by ring]
  rfl

private theorem eval_piece (a b c : Line) (x y z : ℝ) (ha : a.r.n ≠ 0) :
    (Line.piece a b c).eval x y z =
    Datum.piece (data a x y z) (data b x y z) (data c x y z)
      (x+y+z) (b.ar.eval x y z) (c.ar.eval x y z) := by
  unfold Line.piece Line.negPart
  rw [ite_eq_right ha]
  have he : Line.eta.eval x y z = η := by
    change ((1:ℕ):ℝ)-u = 1-u
    rw [Nat.cast_one]
  unfold Datum.piece Datum.gap
  rw [← he]
  rfl

theorem eval_full (a b c : Line) (x y z : ℝ) (ha : a.r.n ≠ 0)
    (hb : b.r.n ≠ 0) (hc : c.r.n ≠ 0) :
    (Line.poly a b c).eval x y z =
    Datum.full (data a x y z) (data b x y z) (data c x y z)
      (x+y+z) (1/4) (a.ar.eval x y z) (b.ar.eval x y z) (c.ar.eval x y z) := by
  unfold Datum.full
  rw [← eval_aff,← eval_aff,← eval_aff,← eval_piece a b c x y z ha,
    ← eval_piece b c a x y z hb,← eval_piece c a b x y z hc]
  rfl

theorem data_w (a : Line) (x y z : ℝ) : (data a x y z).w =
    x*a.r.a.wt + y*a.r.b.wt + z*a.r.c.wt := rfl

private theorem eval_Z (m : ℤ) (x y z : ℝ) : (Line.Z m).eval x y z = m := by
  cases m with
  | ofNat n => rfl
  | negSucc n =>
    change -((n+1:ℕ):ℝ) = ((Int.negSucc n):ℝ)
    simp

theorem data_z (a : Line) (x y z : ℝ) : (data a x y z).z =
    x*a.r.a.z + y*a.r.b.z + z*a.r.c.z := by
  rw [← eval_Z a.r.a.z x y z,← eval_Z a.r.b.z x y z,← eval_Z a.r.c.z x y z]
  rfl

theorem data_bit (a : Line) (x y z : ℝ) : (data a x y z).bit = bit a.i := by
  change (Line.B₁ a.i).eval x y z = _
  cases a.i <;> simp only [Line.B₁,bit,Bool.false_eq_true,ite_false,ite_true]
  · exact Nat.cast_zero
  · exact Nat.cast_one

theorem eval_ρ (a : Line) (x y z : ℝ) : a.ar.eval x y z =
    (x*a.r.a.r + y*a.r.b.r + z*a.r.c.r)*(1/2) := rfl

/-- Pattern t with all three bits set, replacing the fixed one quarter
in each affine term by r. This expression is used for 333 and 221. -/
def transfer (t : Tile) (r x y z : ℝ) :=
  let a : Line := ⟨t.a,true⟩
  let b : Line := ⟨t.b,true⟩
  let c : Line := ⟨t.c,true⟩
  Datum.full (data a x y z) (data b x y z) (data c x y z) (x+y+z) r
    (a.ar.eval x y z) (b.ar.eval x y z) (c.ar.eval x y z)

theorem transfer_quarter (t : Tile) (ha : t.a.n ≠ 0) (hb : t.b.n ≠ 0) (hc : t.c.n ≠ 0) :
    transfer t (1/4) = asForm (quarter t) := by
  funext x y z
  exact (eval_full ⟨t.a,true⟩ ⟨t.b,true⟩ ⟨t.c,true⟩ x y z ha hb hc).symm

/-- Starred 223, bits (1,1,0), middle slope c+(1-μ)a. -/
def starPoly (μ x y z : ℝ) :=
  Datum.full (data starA x y z) (data (starB 1) x y z) (data starC x y z)
    (x+y+z) (1/4) (starA.ar.eval x y z) (z+(1-μ)*x) (starC.ar.eval x y z)

theorem sample_exact (k : ℕ) : starPoly (1-(k:ℝ)/2) = asForm (sample k) := by
  funext x y z
  have hb : (starB k).ar.eval x y z = z+(1-(1-(k:ℝ)/2))*x := by
    rw [eval_ρ]
    norm_num [starB,t223_0]
    ring
  unfold starPoly asForm sample
  rw [eval_full starA (starB k) starC x y z (by decide) (by change (2:ℕ) ≠ 0; decide) (by decide),hb]
  rfl

theorem sample_zero : starPoly 0 = asForm (sample 2) := by
  simpa using sample_exact 2

theorem sample_mid : starPoly (1/2) = asForm (sample 1) := by
  convert sample_exact 1 using 2
  norm_num

theorem sample_one : starPoly 1 = asForm (sample 0) := by
  simpa using sample_exact 0

theorem star_coordinates (x y z : ℝ) :
    let a := data starA x y z
    let b := data (starB 1) x y z
    let c := data starC x y z
    (a.z,b.z,c.z) = (-z,-y,y+z) ∧ (a.w,b.w,c.w) = (x+y,x+z,x) ∧
    (a.bit,b.bit,c.bit) = (1,1,0) ∧
    (starA.ar.eval x y z,(starB 1).ar.eval x y z,starC.ar.eval x y z) = (x+y,z+x/2,x) := by
  simp only [data_z,data_w,data_bit,eval_ρ]
  norm_num [starA,starB,starC,t223_0,Node.wt,bit]
  ring_nf
  simp

end
end Heptagon.ShortEdge.Sensitivity
