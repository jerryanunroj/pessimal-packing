module
public import Certificate.Digits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/- Correctness of packing the seven linear coefficients into one integer.
   All digit bounds follow from the definition of the operations. -/
namespace Pessimal.Cert
namespace Slope
open Finset

theorem digit_at {b : ℕ} (hb : 0 < b) (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < b) (j : ℕ) (hj : j < n) :
    (∑ i ∈ range n, f i * b^i) / b^j % b = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    let g := fun i => f (i+1)
    have eg : (∑ i ∈ range (n+1), f i * b^i) = f 0 + b * (∑ i ∈ range n, g i * b^i) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, mul_one, g, pow_succ]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    have ht := hf 0 (Nat.succ_pos _)
    rw [eg]
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt ht, zero_add]
      exact ih g (fun i h => hf _ (Nat.succ_lt_succ h)) j (Nat.lt_of_succ_lt_succ hj)

theorem mask_eq : mask = ∑ i ∈ range 7, B^i := by
  simp [mask, sum_range_succ]

/-- The representation is deliberately existential. The checker need not
    store or traverse the list of seven signed coefficients. -/
structure Encoded (x : Slope) (f : ℕ → ℤ) : Prop where
  code : x.code = ∑ i ∈ range 7, f i * (B:ℤ)^i
  bound : ∀ i < 7, (f i).natAbs ≤ x.bound

variable {x : Slope} {f : ℕ → ℤ}

theorem Encoded.shift (h : Encoded x f) :
    x.shifted = ∑ i ∈ range 7, (f i + x.bound).toNat * B^i := by
  have he : x.code + (↑(mask * x.bound) : ℤ) =
      ↑(∑ i ∈ range 7, (f i + x.bound).toNat * B^i) := by
    rw [h.code, mask_eq, Nat.cast_mul, Nat.cast_sum, Nat.cast_sum,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hb := h.bound i (mem_range.mp hi)
    have hx : 0 ≤ f i + x.bound := by omega
    rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hx]
    ring
  change (x.code + (↑(mask * x.bound) : ℤ)).natAbs = _
  rw [he, Int.natAbs_natCast]

theorem Encoded.part_eq (h : Encoded x f) (small : x.bound + x.bound < B)
    (i : ℕ) (hi : i < 7) :
    part x.shifted x.bound i = (f i).natAbs := by
  let g (i : ℕ) := (f i + x.bound).toNat
  have hg : ∀ j < 7, g j < B := by
    intro j hj
    have := h.bound j hj
    dsimp [g]
    omega
  change dist (x.shifted / B^i % B) x.bound = _
  rw [h.shift, digit_at (by decide : 0 < B) 7 g hg i hi]
  change (g i - x.bound) + (x.bound - g i) = _
  have := h.bound i hi
  dsimp [g]
  omega

theorem Encoded.le_radius (h : Encoded x f) :
    ∑ i ∈ range 7, (f i).natAbs ≤ x.radius := by
  by_cases hw : B ≤ x.bound + x.bound
  · have e : Nat.ble B (Nat.add x.bound x.bound) = true := by rw [Nat.ble_eq]; exact hw
    dsimp only [radius]
    rw [e]
    change _ ≤ 7 * x.bound
    calc
      _ ≤ ∑ _i ∈ range 7, x.bound := sum_le_sum fun i hi => h.bound i (mem_range.mp hi)
      _ = 7 * x.bound := by simp
  · have e : Nat.ble B (Nat.add x.bound x.bound) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      exact hw (Nat.ble_eq.mp he)
    dsimp only [radius]
    rw [e]
    have h' := h.part_eq (lt_of_not_ge hw)
    let g := part x.shifted x.bound
    change _ ≤ ((g 0 + g 1) + (g 2 + g 3)) + ((g 4 + g 5) + g 6)
    dsimp only [g]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [h' 0 (by decide), h' 1 (by decide), h' 2 (by decide), h' 3 (by decide),
        h' 4 (by decide), h' 5 (by decide), h' 6 (by decide)]
    omega

end Slope
end Pessimal.Cert
