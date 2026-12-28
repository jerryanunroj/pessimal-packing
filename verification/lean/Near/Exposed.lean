module

public import Near.Common
public import Universal.Motion

@[expose] public section

/- Strict exposure is stable under perturbation of the seven directions.
The chosen seven points are obtained from a single alternating sum. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric

variable {m u : Fin 7 → ℂ} {i : Fin 7} {x v : ℂ}

def oppositeChord (u : Fin 7 → ℂ) (i : Fin 7) := u (i+3) - u (i+4)

def Exposes (m u : Fin 7 → ℂ) : Prop :=
  ∀ i j : Fin 7, j ≠ i → det (m j) (oppositeChord u i) < det (m i) (oppositeChord u i)

theorem Exposes.stable (h : Exposes m m) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ closedBall m r, Exposes m u := by
  have he : ∀ᶠ u in 𝓝 m, Exposes m u := by
    unfold Exposes
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hn : j = i
    · exact .of_forall fun _ h => (h hn).elim
    have hc (p : ℂ) : Continuous (fun u : Fin 7 → ℂ => det p (oppositeChord u i)) := by
      unfold oppositeChord det
      fun_prop
    exact ((isOpen_lt (hc (m j)) (hc (m i))).eventually_mem (h i j hn)).mono
      (fun _ hu _ => hu)
  exact Metric.nhds_basis_closedBall.eventually_iff.mp he

private theorem exposed_convex (p v : ℂ) :
    Convex ℝ {x | x = p ∨ det x v < det p v} := by
  intro x hx y hy a b ha hb he
  change x = p ∨ det x v < det p v at hx
  change y = p ∨ det y v < det p v at hy
  change a • x + b • y = p ∨ det (a • x + b • y) v < det p v
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha,zero_smul,zero_add,show b = 1 by linarith,one_smul]
    exact hy
  rcases hb.eq_or_lt with hb | hb
  · rw [← hb,zero_smul,add_zero,show a = 1 by linarith,one_smul]
    exact hx
  have hd : det (a • x+b • y) v = a * det x v + b * det y v := by
    simp only [det,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hh : a * det p v + b * det p v = det p v := by rw [← add_mul,he,one_mul]
  rw [hd]
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · left
      rw [← add_smul,he,one_smul]
    · right
      linarith [mul_lt_mul_of_pos_left hy hb]
  · have hy' : det y v ≤ det p v := hy.elim (fun e => le_of_eq (by rw [e])) LT.lt.le
    right
    linarith [mul_lt_mul_of_pos_left hx ha,mul_le_mul_of_nonneg_left hy' hb.le]

theorem Exposes.unique (h : Exposes m u) (hx : x ∈ convexHull ℝ (range m))
    (hmax : det (m i) (oppositeChord u i) ≤ det x (oppositeChord u i)) : x = m i := by
  have hs : range m ⊆ {y | y = m i ∨ det y (oppositeChord u i) < det (m i) (oppositeChord u i)} := by
    rintro _ ⟨j,rfl⟩
    by_cases he : j = i
    · exact Or.inl (congrArg m he)
    · exact Or.inr (h i j he)
  exact Or.resolve_right (convexHull_min hs (exposed_convex _ _) hx) (not_lt_of_ge hmax)

def supportScore (u : Fin 7 → ℂ) : ℝ := ∑ i : Fin 7, det (u i) (u (i+3))

theorem supportScore_continuous : Continuous supportScore := by
  unfold supportScore det
  fun_prop

/-- Varying point i changes the two summands with first index i and i+4. -/
theorem supportScore_update (u : Fin 7 → ℂ) (i : Fin 7) (x : ℂ) :
    supportScore (Function.update u i x) - supportScore u = det x (oppositeChord u i) - det (u i) (oppositeChord u i) := by
  have h3 : i+3 ≠ i := (by decide : ∀ j : Fin 7, j+3 ≠ j) i
  have h4 : i+4 ≠ i := (by decide : ∀ j : Fin 7, j+4 ≠ j) i
  have h43 : i+4+3 = i := (by decide : ∀ j : Fin 7, j+4+3 = j) i
  have he (j : Fin 7) :
      det (Function.update u i x j) (Function.update u i x (j+3)) - det (u j) (u (j+3)) =
        (if j = i then det x (u (i+3)) - det (u i) (u (i+3)) else 0) +
        (if j = i+4 then det (u (i+4)) x - det (u (i+4)) (u i) else 0) := by
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,Function.update_of_ne h3,ite_true,ite_eq_right h4.symm,add_zero]
    by_cases hk : j = i+4
    · subst j
      simp only [h43,Function.update_self,Function.update_of_ne h4,ite_true,ite_eq_right h4,zero_add]
    have hji : j+3 ≠ i := fun h => hk (add_right_cancel (h.trans h43.symm))
    rw [Function.update_of_ne hj,Function.update_of_ne hji,ite_eq_right hj,ite_eq_right hk,zero_add,sub_self]
  unfold supportScore
  rw [← Finset.sum_sub_distrib]
  simp_rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [oppositeChord,det,Complex.sub_re,Complex.sub_im]
  ring

end
end Pessimal.Near
