module

public import Packing.Jet

@[expose] public section

/- Local polynomial comparison in the nominal two-vector basis.
Each loss is multiplied by its two denominators and a linear weight.
The displayed integer weights are only witnesses. All the inequalities
they must satisfy are tested on the exact second-order coefficients. -/
namespace Pessimal.Near.Basis7
noncomputable section
open Expr

abbrev P2 := Expr × Expr

def minus (x y : P2) : P2 := (x.1-y.1,x.2-y.2)
def times (t : Expr) (x : P2) : P2 := (t*x.1,t*x.2)
def skew (x y : P2) : Expr := x.1*y.2-x.2*y.1
def dot2 (x y : P2) : Expr :=
  num 2*(x.1*y.1+x.2*y.2)+root*(x.1*y.2+x.2*y.1)

/-- Eight coordinates for the four free vertices. -/
def model (i : Fin 7) : P2 :=
  match i with
  | 0 => (num 1,num 0)
  | 1 => (var 0,num 1+var 1)
  | 2 => (num (-1),root)
  | 3 => (var 2-root,root*root-num 1+var 3)
  | 4 => (num 1-root*root+var 4,num 1-root*root+var 5)
  | 5 => (root*root-num 1,num 0-root)
  | 6 => (root+var 6,var 7-num 1)

def edge (i : Fin 7) := minus (model (i+1)) (model i)
def wedge (i : Fin 7) := skew (model i) (model (i+1))
def span (i : Fin 7) := minus (minus (times (num 2) (model i)) (model (i+3))) (model (i+4))

/-- The trial half-chord multiplied by 56 to clear denominators. -/
def scaledChord (i : Fin 7) :=
  minus (times (num 14) (span i))
    (times ((root*root+num 3*root+num 4) * dot2 (span i) (edge (i+3))) (edge (i+3)))

def cross (i j : Fin 7) := skew (scaledChord i) (edge (i+j))

def up (i : Fin 7) := skew (edge (i+1)) (edge (i+2))
def down (i : Fin 7) := skew (edge (i+4)) (edge (i+5))

def upScore (i : Fin 7) :=
  cross i 1*num 56*wedge (i+2) - cross i 2*(num 56*wedge (i+1)-cross i 1)

def downScore (i : Fin 7) :=
  cross i 5*num 56*wedge (i+4) - cross i 4*(num 56*wedge (i+5)-cross i 5)

def sum7 (f : Fin 7 → Expr) : Expr := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6)))))

def row (i : Fin 7) : Expr :=
  num 304192 * up i * down i * sum7 wedge -
  num 8 * (num 246*root*root+num 157*root-num 535) *
    (down i*upScore i+up i*downScore i)

/- To find the table below, maximize a lower bound on every diagonal
coefficient less eight times an upper bound on the absolute off-diagonal
coefficients of the symmetric quadratic part, with the linear weights
bounded by 12 in absolute value. The LP solver was gurobipy with simplex
method 1, one thread, and feasibility and optimality tolerances 1e−9.
Center each column, multiply by 4 and round to the nearest integer.
None of these numerical choices is needed in the proof. -/
def coeff (i : Fin 7) : Idx → ℤ :=
  match i with
  | 0 => ![39,11,48,43,-44,-1,48,11]
  | 1 => ![-44,-48,-48,-43,29,-4,46,-48]
  | 2 => ![44,48,48,25,2,3,11,-4]
  | 3 => ![12,4,3,-27,-33,38,48,-48]
  | 4 => ![44,25,48,9,-1,-38,48,48]
  | 5 => ![44,7,39,14,48,38,43,-7]
  | 6 => ![44,48,20,14,-48,-38,-48,-37]

def weight (i : Fin 7) : Expr :=
  let t := fun j : Idx => num (coeff i j)*var j
  num 4 + t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7

def polynomial : Expr := sum7 (fun i => weight i * row i)

end
end Pessimal.Near.Basis7

