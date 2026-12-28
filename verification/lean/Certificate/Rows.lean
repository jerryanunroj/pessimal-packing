module
public import Certificate.Forms

@[expose] public section

namespace Pessimal.Cert
open Form

abbrev Col := Nat → Int

def entry (i : Nat) (w : Int) (j : Nat) : Int := bif Nat.beq i j then w else 0

/-- The two endpoint constraints on one half-length chord.
    The column values are in P units. The correction and twiceC are
    in P U² units. -/
structure EndRow where
  ok : Bool
  col : Col
  correction : Form
  twiceC : Int

def Polygon.ends (g : Polygon) (xhalf : Vec) (sign : Int) (l r : Nat) (s t : Int) : EndRow :=
  let X := xhalf.mul 2
  let h := cone (X.mul (-sign)) (g.e l) (g.e r)
  let a := g.atLine l s
  let b := g.atLine r t
  let f := cross ((b.sub a).sub xhalf) (g.e r)
  let m := (h.right.lo + h.right.hi) / 2
  let w := h.right.hi - m
  let e := ((cross X a).mul (sign * P)).add (f.mul m)
  let q := (cross X (g.e r)).lo
  ⟨h.ok, fun j => entry l h.left.hi j + entry r h.right.hi j,
   ⟨e.lin, e.err + w * (mag f.lin.c + f.radius)⟩,
   min (q * h.right.lo) (q * h.right.hi)⟩

structure Ray where
  ok : Bool
  col : Col
  cost : Int

def Ray.zero : Ray := ⟨true, fun _ => 0, 0⟩

def Polygon.two (g : Polygon) (z : Vec) (k a b : Nat) : Ray :=
  let h := cone z (g.e a) (g.e b)
  ⟨h.ok, fun j => entry a h.left.hi j + entry b h.right.hi j,
   h.left.hi * g.gap k a + h.right.hi * g.gap k b⟩

def axisBound (z a b c : Range) (A C B : Int) : Int :=
  let i := decide (0 < b.lo)
  let d := (b.orient i).lo
  let w := max 0 (max (-A * (a.orient i).lo) (-C * (c.orient i).lo))
  if 0 < d then min B (up (P * (z.orient i).hi + w) d) else B

def centerBound (z a b c : Vec) (A C B : Int) : Int :=
  let h := axisBound z.x.range a.x.range b.x.range c.x.range A C B
  axisBound z.y.range a.y.range b.y.range c.y.range A C h

structure Fan where
  ok : Bool
  left : Int
  mid : Int
  right : Int

/-- Switch between the two adjacent cones at the shared edge. -/
def fan (z a b c : Vec) : Fan :=
  let l := (cross a b).lo
  let r := (cross b c).lo
  let e := cross a z
  let f := cross z c
  let s := cross z b
  let A := up (P * max 0 s.hi) l
  let C := up (P * max 0 (-s.lo)) r
  let B := max (up (P * e.hi) l) (up (P * f.hi) r)
  ⟨decide (0 < l) && decide (0 < r) && decide (0 ≤ e.lo) && decide (0 ≤ f.lo),
   A, centerBound z a b c A C B, C⟩

def Polygon.three (g : Polygon) (z : Vec) (k b : Nat) : Ray :=
  let a := g.prev b
  let c := g.next b
  let h := fan z (g.e a) (g.e b) (g.e c)
  ⟨h.ok, fun j => entry a h.left j + entry b h.mid j + entry c h.right j,
   h.mid * g.gap k b + max (h.left * g.gap k a) (h.right * g.gap k c)⟩

/-- Score is in P² U² units and columns in P² units. Keeping the
    products exact avoids rounding individual prices and rewards. -/
structure Row where
  ok : Bool
  col : Col
  score : Int

def Row.zero : Row := ⟨true, fun _ => 0, 0⟩

def Row.acc (t r : Row) (w : Nat) : Row :=
  ⟨r.ok && t.ok, fun j => t.col j + Int.ofNat w * r.col j, t.score + Int.ofNat w * r.score⟩

def Polygon.upper (g : Polygon) (i : Nat) : Row :=
  let a := g.e (g.prev i)
  let b := g.e i
  let c := g.e (g.next i)
  let d := (cross a c).lo
  let l := max 0 (cross a b).hi
  let r := max 0 (cross b c).hi
  ⟨decide (0 < d), entry i (-(P*P)), -(up (P*P*l*r) d)⟩

structure Hint where
  mode : Bool
  i : Nat
  k : Nat
  l : Nat
  r : Nat
  u : Nat
  v : Nat
  a : Nat
  b : Nat
  t : Int
  f0 : Int
  f1 : Int
  f2 : Int
  f3 : Int

def Polygon.ray (g : Polygon) (h : Hint) (price : Int) : Ray :=
  let z := (g.e h.i).neg
  if price = 0 then Ray.zero
  else bif h.mode then g.three z h.k h.b else g.two z h.k h.a h.b

def Polygon.direction (g : Polygon) (h : Hint) : Row :=
  let X := g.halfX h.i h.k h.t
  let W := (cross (X.mul 2) (g.e h.i)).lo
  let l := g.ends X 1 h.l h.r h.f0 h.f1
  let r := g.ends X (-1) h.u h.v h.f2 h.f3
  let excess := (exactLin (g.D.mul (-(2*P*U)))).add (l.correction.add r.correction)
  let price := up (max 0 (4*P*U*g.D.range.hi - (l.twiceC + r.twiceC))) (2 * W)
  let t := g.ray h price
  ⟨decide (0 < W) && l.ok && r.ok && t.ok,
   fun j => P * (l.col j + r.col j + entry h.i price j) + price * t.col j,
   -(P * excess.hi + price * t.cost)⟩

/-- A proposed row is one nonnegative integer. Its interpretation is
    total. No proof needs a well-formedness assumption about the input. -/
def digit (w offset base : Nat) : Nat := Nat.mod (Nat.div w offset) base

def index (g : Polygon) (w d : Nat) : Nat := g.idx (digit w d 256)

def frac (w d : Nat) : Int := Int.ofNat (digit w d 4294967296) - 32768

def decode (g : Polygon) (w : Nat) : Hint :=
  ⟨Nat.beq (Nat.mod w 256) 1, index g w 256, index g w (2^48),
   index g w (2^56), index g w (2^64), index g w (2^72), index g w (2^80),
   index g w (2^88), index g w (2^96),
   Int.ofNat (Nat.min 8192 (digit w (2^104) 4294967296)),
   frac w (2^136), frac w (2^168), frac w (2^200), frac w (2^232)⟩

def weight (w : Nat) : Nat := digit w 65536 4294967296

def readRow (g : Polygon) (w : Nat) : Row :=
  bif Nat.beq (Nat.mod w 256) 2 then g.upper (index g w 256)
  else g.direction (decode g w)

def total (g : Polygon) : List Nat → Row
  | [] => Row.zero
  | w :: ws => (total g ws).acc (readRow g w) (weight w)

def greatest (c : Col) : Nat → Int
  | 0 => 0
  | j+1 => max (c j) (greatest c j)

def bundle (g : Polygon) (rows : List Nat) : Bool :=
  let r := total g rows
  let e := budget g.b.d g.oct
  r.ok && decide (e * UU * greatest r.col g.n < P * r.score)

end Pessimal.Cert
