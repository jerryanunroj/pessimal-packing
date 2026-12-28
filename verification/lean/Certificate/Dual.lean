module

public import Certificate.Finite

@[expose] public section

/- Recover ordinary real inequalities from the integers in a leaf.
Scaling each row by P² avoids rounding again after multiplying prices. -/
namespace Pessimal.Cert
noncomputable section
open Finset

namespace WeightedBox

variable {oct : Bool} (u : WeightedBox oct)

def polygon : Polygon := ⟨oct,u.box⟩

def coeff (w j : ℕ) : ℝ := (readRow u.polygon w).col j

def rhs (w : ℕ) : ℝ := (readRow u.polygon w).score / (UU:ℝ)

def bound : ℝ := budget u.box.d oct / (P:ℝ)

def combined (j : ℕ) : ℝ := (u.rows.map fun w => weight w * u.coeff w j).sum

def value : ℝ := (u.rows.map fun w => weight w * u.rhs w).sum

def peak : ℝ := greatest (total u.polygon u.rows).col (nverts oct)

theorem bound_pos : 0 < u.bound :=
  div_pos (by exact_mod_cast u.positive) p_pos

theorem spare_le {v : Params} (h : u.box.Holds v) : v.spare oct ≤ u.bound := by
  rw [bound,le_div_iff₀ p_pos,mul_comm]
  exact budget_upper h.d

private theorem rows_ok (g : Polygon) {ws : List ℕ} (ok : (total g ws).ok = true) :
    ∀ w ∈ ws, (readRow g w).ok = true := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [total,Row.acc,Bool.and_eq_true] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1,ih ok.2⟩

/-- The same row works for every real configuration in the closed box. -/
theorem valid {v : Params} (h : u.box.Holds v) {d : ℕ → ℝ}
    (legal : (scaled v oct d).Legal (nverts oct)) {w : ℕ} (hw : w ∈ u.rows) :
    u.rhs w ≤ ∑ j ∈ range (nverts oct), u.coeff w j * d j := by
  obtain ⟨z,hz⟩ := h.coordinates
  have ok := rows_ok u.polygon (Bool.and_eq_true_iff.mp u.passed).1 w hw
  have hm := (hz.polygon oct d).row legal ok
  rw [rhs,div_le_iff₀ uu_pos,sum_mul]
  refine hm.trans ?_
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  change u.coeff w j * ((UU:ℝ)*d j) = u.coeff w j * d j * UU
  ring

private theorem col_sum (g : Polygon) (ws : List ℕ) (j : ℕ) :
    (ws.map fun w => (weight w:ℝ) * (readRow g w).col j).sum = ((total g ws).col j:ℝ) := by
  induction ws with
  | nil => simp [total,Row.zero]
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,ih,total,Row.acc,Int.cast_add,Int.cast_mul,
      Int.ofNat_eq_natCast,Int.cast_natCast,add_comm]

private theorem score_sum (g : Polygon) (ws : List ℕ) :
    (ws.map fun w => (weight w:ℝ) * ((readRow g w).score / (UU:ℝ))).sum =
      ((total g ws).score:ℝ) / UU := by
  induction ws with
  | nil => simp [total,Row.zero]
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,ih,total,Row.acc,Int.cast_add,Int.cast_mul,
      Int.ofNat_eq_natCast,Int.cast_natCast]
    ring

private theorem least (f : Col) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i < n, (f i:ℝ) ≤ c) : (greatest f n:ℝ) ≤ c := by
  induction n with
  | zero => simpa [greatest] using hc
  | succ n ih =>
    rw [greatest,Int.cast_max]
    exact max_le (hl _ (Nat.lt_succ_self n)) (ih fun i hi => hl _ (Nat.lt_succ_of_lt hi))

theorem peak_spec : 0 ≤ u.peak ∧ (∀ j < nverts oct, u.combined j ≤ u.peak) ∧
    (∀ c, 0 ≤ c → (∀ j < nverts oct, u.combined j ≤ c) → u.peak ≤ c) := by
  have he (j : ℕ) : u.combined j = ((total u.polygon u.rows).col j:ℝ) :=
    col_sum _ _ _
  unfold peak
  simp only [he]
  refine ⟨by exact_mod_cast greatest_nonneg _ _,fun j hj => ?_,fun c => least _ _⟩
  exact_mod_cast le_greatest (total u.polygon u.rows).col hj

theorem dual : u.bound * u.peak < u.value := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp u.passed).2
  have he : u.value = ((total u.polygon u.rows).score:ℝ) / UU := score_sum _ _
  rw [he,bound,peak,div_mul_eq_mul_div,div_lt_div_iff₀ p_pos uu_pos]
  rw [mul_right_comm,mul_comm _ (P:ℝ)]
  exact_mod_cast hh

/- The same weights and real rows, now indexed by their occurrences.
A hint can occur more than once. -/
instance verticesPositive (o : Bool) : NeZero (nverts o) := by
  cases o <;> exact ⟨by decide⟩

def weights (a : Fin u.rows.length) : ℝ := weight (u.rows.get a)

def matrix (a : Fin u.rows.length) (j : Fin (nverts oct)) : ℝ :=
  u.coeff (u.rows.get a) j

def rewards (a : Fin u.rows.length) : ℝ := u.rhs (u.rows.get a)

theorem weights_nonneg (a : Fin u.rows.length) : 0 ≤ u.weights a := Nat.cast_nonneg _

private theorem map_sum (xs : List ℕ) (f : ℕ → ℝ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  calc
    _ = ((List.ofFn xs.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem value_eq : u.value = Tests.dot u.weights u.rewards := map_sum _ _

theorem valid_rows {v : Params} (h : u.box.Holds v) {d : ℕ → ℝ}
    (legal : (scaled v oct d).Legal (nverts oct)) (a : Fin u.rows.length) :
    u.rewards a ≤ Tests.dot (u.matrix a) (fun j => d j) := by
  have ha := u.valid h legal (u.rows.get_mem a)
  rw [Finset.sum_range] at ha
  exact ha

/-- The maximum includes zero, even if every column is negative. -/
theorem peak_eq : u.peak = Tests.peak (Tests.blend u.weights u.matrix) := by
  have eq (j : Fin (nverts oct)) :
      u.combined j = Tests.blend u.weights u.matrix j := map_sum _ _
  have hs := u.peak_spec
  unfold Tests.peak
  apply le_antisymm
  · refine hs.2.2 _ (le_max_left _ _) (fun j hj => ?_)
    rw [eq ⟨j,hj⟩]
    exact (Finset.le_sup' _ (Finset.mem_univ _)).trans (le_max_right _ _)
  · refine max_le hs.1 (Finset.sup'_le _ _ fun j _ => ?_)
    rw [← eq]
    exact hs.2.1 _ j.isLt

/-- Weighted exclusion in the precise real-vector notation of the paper. -/
theorem strict_weighted :
    u.bound * Tests.peak (Tests.blend u.weights u.matrix) <
      Tests.dot u.weights u.rewards := by
  rw [← u.peak_eq,← u.value_eq]
  exact u.dual

end WeightedBox
end
end Pessimal.Cert
