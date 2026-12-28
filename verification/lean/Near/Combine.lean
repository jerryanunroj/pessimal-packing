module

public import Near.Objective
public import Near.Supports

@[expose] public section

/- The seven loss inequalities are multiplied by the chosen weights.
   After reindexing the five cost terms, each ray pays for its costs,
   with a strict reserve on every nonzero height. -/
namespace Pessimal.Near
noncomputable section
open Finset

variable {K : Set ℂ} {M : Shape} {g : Heights}

private theorem nominal_ratio : (1-a)/(1-b) < 128/100 := by
  unfold a b c
  rw [div_lt_iff₀ (by linarith [Heptagon.u2_bounds.2] : 0 < 1-(4*Heptagon.u^2-2)/4)]
  linarith [Heptagon.u2_bounds.2]

private def charge (M : Shape) (g : Heights) (i : Fin 7) :=
  (314/100) * (high M g i 0 + high M g i 4) +
  (113/100) * (high M g i 1 + high M g i 3) +
  (2626/1000) * high M g i 2

private theorem charge_total (M : Shape) (g : Heights) :
    ∑ i, cost M g i = ∑ i, charge M g i := by
  have shift (s : Fin 7) (j : Fin 5) :
      ∑ i, high M g (i+s) j = ∑ i, high M g i j :=
    Equiv.sum_comp (Equiv.addRight s) (fun i => high M g i j)
  simp only [charge,cost,sum_add_distrib,← mul_sum,shift]

private theorem bonus_pos (h : Traced K M a b g) (i : Fin 7) :
    0 ≤ bonus M g a b i := by
  obtain ⟨ha,hb,hc⟩ := h.knots
  have hn := h.high_nonneg i
  exact add_nonneg (add_nonneg
    (mul_nonneg (ha.trans hb).le (add_nonneg (hn 0) (hn 4)))
    (mul_nonneg (by linarith) (add_nonneg (hn 1) (hn 3))))
    (mul_nonneg (by linarith) (hn 2))

private theorem edge_reserve (h : Traced K M a b g)
    (hg : ∀ i j, g i j ≤ 1/100) (i : Fin 7) :
    1001/1000 * charge M g i + 1/1000 * (∑ j, high M g i j) ≤
      7 * (999/1000) * bonus M g a b i := by
  have hn := h.high_nonneg i
  have h₀ : 3117/10000 ≤ b := by unfold b c; linarith [Heptagon.u2_bounds.1]
  have h₁ : 3734/10000 ≤ 1/2-a := by unfold a c; linarith [Heptagon.u2_bounds.1]
  have h₂ : 3764/10000 ≤ 1-2*b := by unfold b c; linarith [Heptagon.u2_bounds.2]
  obtain ⟨left,right⟩ := h.outer hg nominal_ratio i
  rw [Fin.sum_univ_five,bonus,charge]
  linarith only [left,right,hn 1,hn 2,hn 3,
    mul_le_mul_of_nonneg_right h₀ (add_nonneg (hn 0) (hn 4)),
    mul_le_mul_of_nonneg_right h₁ (add_nonneg (hn 1) (hn 3)),
    mul_le_mul_of_nonneg_right h₂ (hn 2)]

theorem Traced.combine (h : Traced K M a b g)
    (hg : ∀ i j, g i j ≤ 1/100) {W : Fin 7 → ℝ}
    (hW : ∀ i, 999/1000 ≤ W i ∧ W i ≤ 1001/1000)
    (hL : ∀ i, loss M i + (∑ j, bonus M g a b j) ≤ cost M g i)
    (hn : 0 ≤ ∑ i, W i * loss M i) :
    g = 0 ∧ (∑ i, W i * loss M i) = 0 := by
  have hp : 0 ≤ ∑ i, bonus M g a b i := sum_nonneg fun i _ => bonus_pos h i
  have one (i : Fin 7) :
      W i * loss M i + 999/1000 * (∑ j, bonus M g a b j) ≤ 1001/1000 * cost M g i := by
    have hc : 0 ≤ cost M g i := by
      unfold cost
      have he := h.high_nonneg
      exact add_nonneg (add_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (he _ _) (he _ _)))
        (mul_nonneg (by norm_num) (add_nonneg (he _ _) (he _ _))))
        (mul_nonneg (by norm_num) (he _ _))
    have hw := hW i
    linarith only [mul_le_mul_of_nonneg_left (hL i) (show 0 ≤ W i by linarith),
      mul_le_mul_of_nonneg_right hw.1 hp,mul_le_mul_of_nonneg_right hw.2 hc]
  have upper := sum_le_sum (s:=univ) (fun i _ => one i)
  rw [sum_add_distrib,sum_const,← mul_sum,charge_total,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  have lower := sum_le_sum (s:=univ) (fun i _ => edge_reserve h hg i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at lower
  have hp' (i : Fin 7) : 0 ≤ ∑ j, high M g i j := sum_nonneg fun j _ => h.high_nonneg i j
  have ht : 0 ≤ ∑ i, ∑ j, high M g i j := sum_nonneg fun i _ => hp' i
  have eq : ∑ i, ∑ j, high M g i j = 0 := by linarith only [lower,upper,ht,hn]
  refine ⟨?_,by linarith only [lower,upper,ht,hn]⟩
  funext i j
  have ei := (sum_eq_zero_iff_of_nonneg (fun i _ => hp' i)).mp eq i (mem_univ i)
  have eij := (sum_eq_zero_iff_of_nonneg (fun j _ => h.high_nonneg i j)).mp ei j (mem_univ j)
  exact (mul_eq_zero.mp eij).resolve_left (h.order i).1.ne'

end
end Pessimal.Near
