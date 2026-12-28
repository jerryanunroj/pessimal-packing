module

@[expose] public section

/- The checker uses integers throughout. No information from the search is
   used to set the endpoints of a box, the affine enclosures or the prices. -/
namespace Pessimal.Cert

def Q : Int := 4194304
def P : Int := 8388608
def G : Int := 8192
def U : Int := 274877906944
def UU : Int := 75557863725914323419136

def up (a b : Int) : Int := -((-a) / b)

structure Range where
  lo : Int
  hi : Int
  deriving Repr, BEq

namespace Range

def neg (x : Range) : Range := ⟨-x.hi, -x.lo⟩

def orient (x : Range) (i : Bool) : Range := bif i then x else x.neg

def clip (x : Range) (l h : Int) : Range := ⟨max x.lo l, min x.hi h⟩

def trimHi (x : Range) (h : Int) : Range := ⟨x.lo, min x.hi h⟩

def trimLo (x : Range) (l : Int) : Range := ⟨max x.lo l, x.hi⟩

def empty (x : Range) : Bool := decide (x.hi < x.lo)

def half (x : Range) (left : Bool) : Range :=
  let m := (x.lo + x.hi).tdiv 2
  bif left then ⟨x.lo, m⟩ else ⟨m, x.hi⟩

end Range

structure Box where
  d : Range
  x : Range
  y : Range
  a : Range
  b : Range
  c : Range
  h : Range
  deriving Repr, BEq

def nverts (oct : Bool) : Nat := bif oct then 8 else 12

def root (oct : Bool) (j : Nat) : Box :=
  let k := 579 * Q / 400
  let w := 2 * Q - k
  let m := bif oct then 5 * Q / 8 else Q / 2
  let s := bif oct then 0 else Q / 2
  let r := bif oct then 0 else Q - 579 * Q / 800
  let d : Range := bif oct then ⟨2*Q, 9*Q/4⟩ else
     ⟨k+w*j/16, k+w*((j:Int)+1)/16⟩
  ⟨d, ⟨0,m⟩, ⟨0,m⟩, ⟨-s,s⟩, ⟨-r,r⟩, ⟨-s,s⟩, ⟨-r,r⟩⟩

def Box.cover (z : Box) (j : Nat) (l : Bool) : Box :=
  match j with
  | 0 => { z with d := z.d.half l }
  | 1 => { z with x := z.x.half l }
  | 2 => { z with y := z.y.half l }
  | 3 => { z with a := z.a.half l }
  | 4 => { z with b := z.b.half l }
  | 5 => { z with c := z.c.half l }
  | _ => { z with h := z.h.half l }

def Box.empty (z : Box) : Bool :=
  z.d.empty || z.x.empty || z.y.empty || z.a.empty ||
  z.b.empty || z.c.empty || z.h.empty

def Box.s (z : Box) : Range :=
  ⟨(z.d.lo-Q)/2, up (z.d.hi-Q) 2⟩

def Box.r (z : Box) : Range :=
  ⟨Q - up z.d.hi 2, Q - z.d.lo / 2⟩

structure Side where
  x : Range
  y : Range
  a : Range
  b : Range

def Side.orient (p : Side) (i j : Bool) : Side :=
  ⟨p.x.orient i, p.y.orient j, p.a.orient i, p.b.orient j⟩

/-- Clip four intervals by (s+x)(r+b) ≤ (1/2+a)(s+y). The empty
    interval is propagated by every subsequent intersection. -/
def Side.cut (p : Side) (s r : Range) : Side :=
  let A := max 0 (s.lo + p.x.lo)
  let B := max 0 (r.lo + p.b.lo)
  let C := Q/2 + p.a.hi
  let D := s.hi + p.y.hi
  let l := A * B
  let h := C * D
  let x := if C < 0 ∨ D < 0 ∨ h < l then ⟨1,0⟩
           else if 0 < B then p.x.trimHi (up h B - s.lo) else p.x
  let b := if 0 < A then p.b.trimHi (up h A - r.lo) else p.b
  let a := if 0 < D then p.a.trimLo (l / D - Q/2) else p.a
  let y := if 0 < C then p.y.trimLo (l / C - s.hi) else p.y
  ⟨x,y,a,b⟩

def Side.turn (p : Side) (s r : Range) (i j : Bool) : Side :=
  ((p.orient i j).cut s r).orient i j

def Side.turns (p : Side) (s r : Range) : Side :=
  let p := { p with b := p.b.clip (-r.hi) r.hi }
  let p := p.turn s r true true
  let p := p.turn s r true false
  let p := p.turn s r false true
  p.turn s r false false

def Box.pass (z : Box) (oct : Bool) : Box :=
  let x := z.x.clip z.y.lo z.s.hi
  let y := z.y.clip 0 x.hi
  let x := x.clip 0 z.s.hi
  let y := y.clip 0 x.hi
  bif oct then {z with x, y} else
    let f := Side.turns ⟨x,y,z.a,z.b⟩ z.s z.r
    let g := Side.turns ⟨f.y,f.x,z.c,z.h⟩ z.s z.r
    ⟨z.d, g.y, g.x, f.a, f.b, g.a, g.b⟩

def Box.tight (z : Box) (oct : Bool) : Box := (z.pass oct).pass oct

def budget (d : Range) (oct : Bool) : Int :=
  let v := (bif oct then 19 else 44) * Q
  let w := (bif oct then 1 else -3) * (625 * Q * Q)
  let t := min (25*d.hi) (max (25*d.lo) v)
  up (((2*v-t)*t+w)*P) (625 * Q * Q)

end Pessimal.Cert
