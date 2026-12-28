module

public import KernelH.Sensitivity.Expansion

@[expose] public section

/- The standard packets are deliberately conservative. To determine
six decimal places, cancel the positive and negative central values
at additions of degree zero before propagating the next product's
uncertainty. This never changes the real polynomial. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Coeff Finset

private theorem cast_diff (a b : ℕ) :
    ((a-b:ℕ):ℝ) - ((b-a:ℕ):ℝ) = (a:ℝ)-b := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero,sub_zero]
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    ring

theorem zero_rep (s : Expr 0) :
    (∀ x y z, s.eval x y z = s.eval 0 0 0) ∧
    |s.eval 0 0 0 * (Coeff.scale:ℝ)^s.pack.w - ((s.pack.p-s.pack.n:ℕ):ℝ)
      + ((s.pack.n-s.pack.p:ℕ):ℝ)| ≤ (s.pack.e:ℝ) := by
  obtain ⟨α,fα,q,hq,hp,hn,he,_,hf⟩ := s.rep
  have hi (i) : (q i).i = 0 := by have := (hq i).1; omega
  have hj (i) : (q i).j = 0 := by have := (hq i).1; omega
  have ev (x y z : ℝ) : s.eval x y z = ∑ i, (q i).v := by
    simpa only [Term.atPoint,hi,hj,Nat.zero_sub,pow_zero,mul_one] using hf x y z
  constructor
  · intro x y z
    rw [ev,ev]
  rw [sub_add,cast_diff,← sub_add,ev,hp,hn,he]
  simp only [Term.idx,hi,hj,mul_zero,add_zero,pow_zero,mul_one,Nat.cast_sum,sum_mul,
    ← sum_sub_distrib,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (hq i).2)

def cancel : {d : ℕ} → Expr d → Expr d
  | 0, s => .atom ⟨s.pack.p-s.pack.n,s.pack.n-s.pack.p,s.pack.e,s.pack.w,
      s.eval 0 0 0,(zero_rep s).2⟩
  | _+1, s => s

private theorem cancel_eval (x y z : ℝ) {d : ℕ} (s : Expr d) :
    (cancel s).eval x y z = s.eval x y z := by
  cases d with
  | zero => exact ((zero_rep s).1 x y z).symm
  | succ n => rfl

def tighten : {d : ℕ} → Expr d → Expr d
  | _, .add s t => cancel (.add (tighten s) (tighten t))
  | _, .neg s => .neg (tighten s)
  | _, .mul s t => .mul (tighten s) (tighten t)
  | _, s => s

theorem tighten_eval (x y z : ℝ) {d : ℕ} (s : Expr d) :
    (tighten s).eval x y z = s.eval x y z := by
  induction s <;> simp only [tighten,cancel_eval,Expr.eval, *]

end
end Heptagon.ShortEdge.Sensitivity
