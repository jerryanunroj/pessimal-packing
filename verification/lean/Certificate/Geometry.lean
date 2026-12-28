module
public import Packing.Basic
public import Certificate.Box

@[expose] public section

namespace Pessimal.Cert
noncomputable section

/-- Parameters after the two chord vectors have been sent to the axes. -/
structure Params where
  d : ℝ
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  h : ℝ

namespace Params

def s (v : Params) : ℝ := (v.d-1)/2

def r (v : Params) : ℝ := 1-v.d/2

def point12 (v : Params) (i : Nat) : ℂ :=
  match i with
  | 0 => ⟨-v.a,-1-v.b⟩
  | 1 => ⟨1/2,-v.d/2⟩
  | 2 => ⟨v.x+v.d/2,v.y-1/2⟩
  | 3 => ⟨v.x+v.h+1,v.y+v.c⟩
  | 4 => ⟨v.x+v.d/2,v.y+1/2⟩
  | 5 => ⟨1/2,v.d/2⟩
  | 6 => ⟨-v.a,1-v.b⟩
  | 7 => ⟨-1/2,v.d/2⟩
  | 8 => ⟨v.x-v.d/2,v.y+1/2⟩
  | 9 => ⟨v.x+v.h-1,v.y+v.c⟩
  | 10 => ⟨v.x-v.d/2,v.y-1/2⟩
  | _ => ⟨-1/2,-v.d/2⟩

def point (v : Params) (oct : Bool) (i : Nat) : ℂ :=
  v.point12 (bif oct then i+i/2+1 else i)

def edge (v : Params) (oct : Bool) (i : Nat) : ℂ :=
  v.point oct ((i+1) % nverts oct) - v.point oct i

def poly (v : Params) (oct : Bool) : ℝ :=
  bif oct then v.d^2 + 2*v.d - 1 else 3 + v.d^2

def spare (v : Params) (oct : Bool) : ℝ := 88/25 * v.d - v.poly oct

end Params

/-- Two normalized rectangles together with the additional chord ends
    in the twelve-vertex case. Oriented edges leave all other vertices
    strictly to the left. -/
structure Marked (K : Set ℂ) (oct : Bool) (v : Params) : Prop where
  body : Body K
  strict : StrictConvex ℝ K
  chord : ChordBound K v.d
  one_lt : 1 < v.d
  pos : 0 ≤ v.y
  order : v.y ≤ v.x
  span : v.x ≤ v.s
  eight : oct = true → 2 ≤ v.d ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 0 ∧ v.h = 0
  twelve : oct = false → v.d < 2 ∧ |v.a| ≤ 1/2 ∧ |v.b| ≤ v.r ∧ |v.c| ≤ 1/2 ∧ |v.h| ≤ v.r
  vertex : ∀ i < nverts oct, v.point oct i ∈ frontier K
  oriented : ∀ i < nverts oct, ∀ j < nverts oct, j ≠ i → j ≠ (i+1) % nverts oct →
    0 < det (v.edge oct i) (v.point oct j - v.point oct i)

end
end Pessimal.Cert
