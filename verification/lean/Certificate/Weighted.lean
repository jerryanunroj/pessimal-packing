module
public import Certificate.Direction

@[expose] public section

namespace Pessimal.Cert
noncomputable section
open Finset

theorem greatest_nonneg (m : Col) (n : ℕ) : 0 ≤ greatest m n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_max_of_le_right ih

theorem le_greatest (m : Col) {i n : ℕ} (hi : i < n) : m i ≤ greatest m n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [greatest]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|e
    · exact le_max_of_le_right (ih h)
    · rw [e]
      exact le_max_left _ _

end
end Pessimal.Cert

/- Real linear combinations of arbitrary finite families of tests. -/
namespace Pessimal.Tests
noncomputable section
open Set

variable {ι ν : Type*} [Fintype ι]

def dot (c d : ι → ℝ) : ℝ := ∑ j, c j * d j

variable {c d : ι → ℝ} {e : ℝ}

theorem weaken {c' : ι → ℝ} {v v' : ℝ} (hd : ∀ j, 0 ≤ d j)
    (h : v ≤ dot c d) (hm : ∀ j, c j ≤ c' j) (hv : v' ≤ v) :
    v' ≤ dot c' d :=
  hv.trans (h.trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hm j) (hd j)))

variable [Nonempty ι]

/-- The greatest coefficient, with zero as an additional choice. -/
def peak (c : ι → ℝ) : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty c)

theorem dot_bound (c : ι → ℝ) (hd : ∀ j, 0 ≤ d j) (he : ∑ j, d j ≤ e) :
    dot c d ≤ e * peak c := by
  calc
    _ ≤ ∑ j, peak c * d j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right
        ((Finset.le_sup' c hj).trans (le_max_right _ _)) (hd j)
    _ = peak c * ∑ j, d j := (Finset.mul_sum _ _ _).symm
    _ ≤ peak c * e := mul_le_mul_of_nonneg_left he (le_max_left _ _)
    _ = e * peak c := mul_comm _ _

/-- The simplex support value is attained, including the case when all
coefficients are nonpositive. -/
theorem dot_max (c : ι → ℝ) (he : 0 ≤ e) :
    IsGreatest {x : ℝ | ∃ d, (∀ j, 0 ≤ d j) ∧ (∑ j, d j) ≤ e ∧ dot c d = x}
      (e * peak c) := by
  classical
  refine ⟨?_,?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
    rw [peak,hi]
    rcases le_total (c i) 0 with hc | hc
    · refine ⟨fun _ => 0,fun _ => le_rfl,by simpa,?_⟩
      simp [dot,max_eq_left hc]
    · refine ⟨fun j => if j = i then e else 0,fun j => by by_cases h : j = i <;> simp [h,he],by simp,?_⟩
      simp [dot,mul_ite,max_eq_right hc,mul_comm]
  · rintro x ⟨d,hd,hs,rfl⟩
    exact dot_bound c hd hs

variable [Fintype ν] {m : ν → ι → ℝ} {w v : ν → ℝ}

def blend (w : ν → ℝ) (m : ν → ι → ℝ) (j : ι) : ℝ := ∑ a, w a * m a j

omit [Nonempty ι] in
theorem combine (hw : ∀ a, 0 ≤ w a) (hr : ∀ a, v a ≤ dot (m a) d) :
    dot w v ≤ dot (blend w m) d := by
  calc
    _ ≤ ∑ a, w a * dot (m a) d :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr a) (hw a)
    _ = _ := by
      simp only [dot,blend,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]

/-- Weighted exclusion (dual). No sign assumption is placed on the
matrix or the right hand side. -/
theorem exclusion (hw : ∀ a, 0 ≤ w a) (hdual : e * peak (blend w m) < dot w v) :
    ¬ ∃ d, (∀ j, 0 ≤ d j) ∧ (∑ j, d j) ≤ e ∧ ∀ a, v a ≤ dot (m a) d := by
  rintro ⟨d,hd,hs,hr⟩
  exact hdual.not_ge ((combine hw hr).trans (dot_bound _ hd hs))

/-- The box version permits the original rows and budget to depend
arbitrarily on a parameter. The relaxed data need only be valid throughout
the given set. -/
theorem box_exclusion {Ω : Type*} {B : Set Ω} {M : Ω → ν → ι → ℝ}
    {V : Ω → ν → ℝ} {E : Ω → ℝ}
    (hm : ∀ x ∈ B, ∀ a j, M x a j ≤ m a j) (hv : ∀ x ∈ B, ∀ a, v a ≤ V x a)
    (he : ∀ x ∈ B, E x ≤ e)
    (hw : ∀ a, 0 ≤ w a) (hdual : e * peak (blend w m) < dot w v) :
    ¬ ∃ x ∈ B, ∃ d, (∀ j, 0 ≤ d j) ∧ (∑ j, d j) ≤ E x ∧
      ∀ a, V x a ≤ dot (M x a) d := by
  rintro ⟨x,hx,d,hd,hs,hr⟩
  exact exclusion hw hdual ⟨d,hd,hs.trans (he x hx),
    fun a => weaken hd (hr a) (hm x hx a) (hv x hx a)⟩

end
end Pessimal.Tests
