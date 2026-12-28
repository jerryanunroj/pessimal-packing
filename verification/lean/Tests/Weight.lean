module

public import Tests.Direction

@[expose] public section

/- Conversion from directional tests to matrices. -/
namespace Pessimal.Tests
noncomputable section
open Set

variable {ι ν : Type*} [Fintype ι]

section Coefficients

variable [DecidableEq ι]

/-- Coefficient on an edge in the two endpoint constraints. -/
def Pair.coeff (u : Pair ι) (j : ι) : ℝ :=
  (if j = u.l then u.α else 0) + (if j = u.r then u.β else 0)

theorem Pair.coeff_dot (u : Pair ι) (d : ι → ℝ) :
    dot u.coeff d = u.charge d := by
  simp [dot,Pair.coeff,Pair.charge,add_mul,ite_mul,Finset.sum_add_distrib]

def row (u v : Pair ι) (i : ι) (p : ℝ) (q : ι → ℝ) (j : ι) : ℝ :=
  u.coeff j + v.coeff j + p * ((if j = i then 1 else 0) + q j)

/-- Exact matrix form even if a chosen edge appears multiple times. -/
theorem row_dot (u v : Pair ι) (i : ι) (p : ℝ) (q d : ι → ℝ) :
    dot (row u v i p q) d =
      u.charge d + v.charge d + p * (d i + ∑ j, q j * d j) := by
  rw [← u.coeff_dot d, ← v.coeff_dot d]
  simp [dot,row,mul_assoc,add_mul,ite_mul,Finset.sum_add_distrib,← Finset.mul_sum]

/-- An individual cap bound is an ordinary row with one negative entry. -/
theorem negative_row (d : ι → ℝ) (i : ι) (b : ℝ) :
    -b ≤ dot (fun j => if j = i then -1 else 0) d ↔ d i ≤ b := by
  simp [dot,ite_mul]

end Coefficients

end
end Pessimal.Tests
