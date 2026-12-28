module
public import Certificate.Box
public import Certificate.Digits

@[expose] public section

namespace Pessimal.Cert

def mag (z : Int) : Int := Int.ofNat (Int.natAbs z)

/-- The first seven entries are the independent deviations from the center. -/
structure Lin where
  c : Int
  f : Slope

namespace Lin

def const (z : Int) : Lin := ⟨z, Slope.zero⟩

/-- At scale 4Q, an interval is represented exactly, including when its
    midpoint lies between grid points. -/
def coord (x : Range) (i : Nat) : Lin :=
  ⟨2 * (x.lo + x.hi), Slope.coord i (2 * (x.hi - x.lo))⟩

def halfCoord (x : Range) (i : Nat) : Lin :=
  ⟨x.lo + x.hi, Slope.coord i (x.hi - x.lo)⟩

def neg (x : Lin) : Lin := ⟨-x.c, x.f.neg⟩

def add (x y : Lin) : Lin := ⟨x.c + y.c, x.f.add y.f⟩

def sub (x y : Lin) : Lin := ⟨x.c - y.c, x.f.sub y.f⟩

def mul (x : Lin) (k : Int) : Lin := ⟨x.c * k, x.f.mul k⟩

def rad (x : Lin) : Int := Int.ofNat x.f.radius

def range (x : Lin) : Range := ⟨x.c-x.rad, x.c+x.rad⟩

end Lin

structure Vec where
  x : Lin
  y : Lin

def Vec.neg (a : Vec) : Vec := ⟨a.x.neg, a.y.neg⟩
def Vec.add (a b : Vec) : Vec := ⟨a.x.add b.x, a.y.add b.y⟩
def Vec.sub (a b : Vec) : Vec := ⟨a.x.sub b.x, a.y.sub b.y⟩
def Vec.mul (a : Vec) (k : Int) : Vec := ⟨a.x.mul k, a.y.mul k⟩
def Vec.axis (a : Vec) (horiz : Bool) : Lin := bif horiz then a.x else a.y

/-- Affine form with a symmetric remainder. -/
structure Form where
  lin : Lin
  err : Int

namespace Form

def exactLin (a : Lin) : Form := ⟨a, 0⟩

def add (a b : Form) : Form := ⟨a.lin.add b.lin, a.err + b.err⟩

def mul (a : Form) (k : Int) : Form := ⟨a.lin.mul k, a.err * mag k⟩

def radius (a : Form) : Int := a.err + a.lin.rad

def lo (a : Form) : Int := a.lin.c - a.radius
def hi (a : Form) : Int := a.lin.c + a.radius

def cross (a b : Vec) : Form :=
  ⟨⟨a.x.c * b.y.c - a.y.c * b.x.c, 
      ((a.x.f.mul b.y.c).add (b.y.f.mul a.x.c)).sub
        ((a.y.f.mul b.x.c).add (b.x.f.mul a.y.c))⟩,
    a.x.rad * b.y.rad + a.y.rad * b.x.rad⟩

end Form

open Form

def vertex12 (b : Box) (i : Nat) : Vec :=
  let d := Lin.halfCoord b.d 0
  let x := Lin.coord b.x 1
  let y := Lin.coord b.y 2
  let a := Lin.coord b.a 3
  let v := Lin.coord b.b 4
  let c := Lin.coord b.c 5
  let h := Lin.coord b.h 6
  let half := Lin.const (2*Q)
  let one := Lin.const (4*Q)
  match i with
  | 0 => ⟨a.neg, one.neg.sub v⟩
  | 1 => ⟨half, d.neg⟩
  | 2 => ⟨x.add d, y.sub half⟩
  | 3 => ⟨(x.add h).add one, y.add c⟩
  | 4 => ⟨x.add d, y.add half⟩
  | 5 => ⟨half, d⟩
  | 6 => ⟨a.neg, one.sub v⟩
  | 7 => ⟨half.neg, d⟩
  | 8 => ⟨x.sub d, y.add half⟩
  | 9 => ⟨(x.add h).sub one, y.add c⟩
  | 10 => ⟨x.sub d, y.sub half⟩
  | _ => ⟨half.neg, d.neg⟩

structure Polygon where
  oct : Bool
  b : Box

namespace Polygon

def n (g : Polygon) : Nat := nverts g.oct

def idx (g : Polygon) (i : Nat) : Nat := Nat.mod i g.n

def next (g : Polygon) (i : Nat) : Nat := g.idx (Nat.succ i)

def prev (g : Polygon) (i : Nat) : Nat := g.idx (Nat.add i (Nat.sub g.n 1))

def pt (g : Polygon) (i : Nat) : Vec :=
  vertex12 g.b (bif g.oct then i+i/2+1 else i)

def edge (g : Polygon) (i : Nat) : Vec := (g.pt (g.next i)).sub (g.pt i)

/-- Scale positions from 4Q to U. -/
def p (g : Polygon) (i : Nat) : Vec := (g.pt i).mul (2*G)
def e (g : Polygon) (i : Nat) : Vec := (g.edge i).mul (2*G)
def D (g : Polygon) : Lin := (Lin.coord g.b.d 0).mul (2*G)

def atLine (g : Polygon) (i : Nat) (f : Int) : Vec :=
  (g.p i).add ((g.edge i).mul (2*f))

def halfX (g : Polygon) (i k : Nat) (t : Int) : Vec :=
  (((g.pt i).sub (g.pt k)).mul G).add ((g.edge i).mul t)

def gap (g : Polygon) (k i : Nat) : Int :=
  bif Nat.beq k i || Nat.beq k (g.next i) then 0 else
    max 0 (cross ((g.p i).sub (g.p k)) (g.e i)).hi

end Polygon

/-- The central integer is only a guess. The residual gives a second
    enclosure which retains cancellation in the linear part. -/
def ratio (a b : Form) : Range :=
  let z := P * a.lin.c / b.lin.c
  let f := (a.mul P).add (b.mul (-z))
  let lo := max (P * a.lo / b.hi) (z - up (max 0 (-f.lo)) b.lo)
  let hi := min (up (P * a.hi) b.lo) (z + up (max 0 f.hi) b.lo)
  ⟨lo,hi⟩

structure Cone where
  ok : Bool
  left : Range
  right : Range

def ratios (a b c : Form) : Cone :=
  ⟨decide (0 < c.lo) && decide (0 ≤ a.lo) && decide (0 ≤ b.lo), ratio a c, ratio b c⟩

def cone (z a b : Vec) : Cone :=
  let d := cross a b
  if 0 < d.lin.c then ratios (cross z b) (cross a z) d
  else ratios (cross b z) (cross z a) (cross b a)

end Pessimal.Cert
