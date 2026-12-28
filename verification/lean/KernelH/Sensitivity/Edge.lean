module

public import KernelH.Sensitivity.Expansion

@[expose] public section

/- Restriction to b = 0 retains the eight monomials with index below 8.
Their uniqueness can also be checked in the univariate edge polynomial. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Coeff Finset

def Edge (f : Form) (d : ℕ → ℝ) : Prop :=
  ∀ a c, f a 0 c = ∑ i ∈ range 8, d i * a^i * c^(7-i)

def EdgeTest (f : Form) : Prop := ∃ d, Edge f d ∧ ∀ i < 8, 0 ≤ d i

variable {f : Form} {d e : ℕ → ℝ}

theorem Expansion.edge (h : Expansion f d) : Edge f d := by
  intro a c
  rw [h.1]
  have hs : range 8 ⊆ range 57 := range_mono (by decide)
  rw [← sum_subset hs]
  · apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    simp only [weight,Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt,pow_zero,mul_one,
      add_zero,mul_assoc]
  · intro i _ hi
    have hp := Nat.div_pos (Nat.le_of_not_lt (mt mem_range.mpr hi)) (by decide)
    simp only [weight,zero_pow hp.ne',mul_zero,zero_mul]

private def encodeEdge (d : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ range 8, Polynomial.C (d i) * Polynomial.X^i

private theorem eval_encodeEdge (h : Edge f d) (x : ℝ) :
    (encodeEdge d).eval x = f x 0 1 := by
  simp only [encodeEdge,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,h x 1,one_pow,mul_one]

theorem Edge.unique (h : Edge f d) (k : Edge f e) {i : ℕ} (hi : i < 8) : d i = e i := by
  have he : encodeEdge d = encodeEdge e := Polynomial.funext fun x =>
    (eval_encodeEdge h x).trans (eval_encodeEdge k x).symm
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff i) he
  simpa only [encodeEdge,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,sum_ite_eq,
    ite_eq_left (mem_range.mpr hi)] using hc

theorem EdgeTest.coeff_nonneg (h : EdgeTest f) (hf : Homogeneous f) {i : ℕ} (hi : i < 8) :
    0 ≤ coeff f i := by
  obtain ⟨d,hd,hv⟩ := h
  rw [hf.expansion.edge.unique hd hi]
  exact hv i hi

/-- Any nonnegative expansion in the original 36 coefficients passes
the restriction to the edge. -/
theorem test_implies_edge (h : Expansion f d) (hp : ∀ i ∈ Table.indices, 0 ≤ d i) :
    EdgeTest f := by
  refine ⟨d,h.edge,fun i hi => hp i ((Table.valid i).mpr ?_)⟩
  omega

end
end Heptagon.ShortEdge.Sensitivity
