module

@[expose] public section

namespace Pessimal.Cert

/-- A linear coefficient vector is stored as the value of a polynomial
    at a large integer. The second field bounds each coefficient before
    evaluation. No machine word size assumptions are used. -/
structure Slope where
  code : Int
  bound : Nat

namespace Slope

def B : Nat := 2^160

def mask : Nat := 1+B+B^2+B^3+B^4+B^5+B^6

def zero : Slope := ⟨0,0⟩

def coord (i : Nat) (a : Int) : Slope :=
  ⟨Int.mul a (Int.ofNat (Nat.pow B i)), a.natAbs⟩

def neg (x : Slope) : Slope := ⟨Int.neg x.code, x.bound⟩

def add (x y : Slope) : Slope :=
  ⟨Int.add x.code y.code, Nat.add x.bound y.bound⟩

def sub (x y : Slope) : Slope :=
  ⟨Int.sub x.code y.code, Nat.add x.bound y.bound⟩

def mul (x : Slope) (k : Int) : Slope :=
  ⟨Int.mul x.code k, Nat.mul x.bound k.natAbs⟩

def dist (x y : Nat) : Nat := Nat.add (Nat.sub x y) (Nat.sub y x)

def part (d w i : Nat) : Nat :=
  dist (Nat.mod (Nat.div d (Nat.pow B i)) B) w

def shifted (x : Slope) : Nat :=
  (Int.add x.code (Int.ofNat (Nat.mul mask x.bound))).natAbs

/-- When the coefficients are too large, use the triangle inequality.
    Otherwise shift all seven digits into the nonnegative range first. -/
def radius (x : Slope) : Nat :=
  let w := x.bound
  let d := x.shifted
  bif Nat.ble B (Nat.add w w) then Nat.mul 7 w else
  Nat.add (Nat.add (Nat.add (part d w 0) (part d w 1)) (Nat.add (part d w 2) (part d w 3)))
    (Nat.add (Nat.add (part d w 4) (part d w 5)) (part d w 6))

end Slope

end Pessimal.Cert
