module

public import Packing.Weighted
public import Packing.MatrixBound
import Mathlib.Tactic.FinCases

@[expose] public section

/- The only finite sign computation for the nominal local comparison. -/
namespace Pessimal.Near.Basis7
noncomputable section
open Filter Topology


/- The matrix is checked one upper-triangular row at a time to bound
   working memory on systems replaying the proof. -/
def Jet.rowTest (a : Jet) (i : Idx) : Bool :=
  (a.grad i).zeroTest && all8 (fun j => if j < i then true else a.testPair i j)

private theorem cub_add_comm (x y : Cub) : x + y = y + x := by
  change Cub.mk (x.x+y.x) (x.y+y.y) (x.z+y.z) = Cub.mk (y.x+x.x) (y.y+x.y) (y.z+x.z)
  rw [Int.add_comm x.x, Int.add_comm x.y, Int.add_comm x.z]

theorem Jet.testPair_comm (a : Jet) (i j : Idx) : a.testPair i j = a.testPair j i := by
  dsimp only [testPair]
  rw [cub_add_comm (a.mat i j)]
  by_cases h : i = j
  · subst j; rfl
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]

private theorem all8_true {p : Idx → Bool} (h : ∀ i, p i = true) : all8 p = true := by
  simp only [all8,h,Bool.and_true]

theorem Jet.test_of_rows {a : Jet} (hz : a.val.zeroTest = true)
    (hr : ∀ i, a.rowTest i = true) : a.test = true := by
  have hu : ∀ i j, i ≤ j → a.testPair i j = true := by
    intro i j hij
    have h := all8_ok (Bool.and_eq_true_iff.mp (hr i)).2 j
    exact (ite_eq_right (not_lt.mpr hij)).symm.trans h
  refine Bool.and_eq_true_iff.mpr ⟨hz,all8_true fun i => Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp (hr i)).1,all8_true fun j => ?_⟩⟩
  rcases le_total i j with hij | hji
  · exact hu i j hij
  · exact (a.testPair_comm i j).trans (hu j i hji)

set_option maxHeartbeats 2000000 in
theorem polynomial_row0 : polynomial.j.rowTest 0 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row1 : polynomial.j.rowTest 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row2 : polynomial.j.rowTest 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row3 : polynomial.j.rowTest 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row4 : polynomial.j.rowTest 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row5 : polynomial.j.rowTest 5 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row6 : polynomial.j.rowTest 6 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem polynomial_row7 : polynomial.j.rowTest 7 = true := by decide +kernel

theorem polynomial_test : polynomial.j.test = true := by
  refine Jet.test_of_rows (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact polynomial_row0
  · exact polynomial_row1
  · exact polynomial_row2
  · exact polynomial_row3
  · exact polynomial_row4
  · exact polynomial_row5
  · exact polynomial_row6
  · exact polynomial_row7


theorem polynomial_bound :
    ∀ᶠ x in 𝓝 (0:V), 0 ≤ polynomial.f x ∧ (polynomial.f x = 0 → x = 0) :=
  polynomial.local_bound polynomial_test

end
end Pessimal.Near.Basis7


