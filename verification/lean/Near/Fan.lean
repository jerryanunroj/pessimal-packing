module

public import Near.FanSlice

@[expose] public section

/- Twice the area dominates the polygon shoelace sum plus the linear
contributions of the thirty-five radial overshoots. -/
namespace Pessimal.Near
noncomputable section
open Set MeasureTheory Fan

variable {M : Shape} {K : Set ℂ} {a b : ℝ} {g : Heights}

namespace Fan

def firstOrder (M : Shape) (g : Heights) (a b : ℝ) (i : Fin 7) (k : Fin 6) : ℝ :=
  (1+lift g i k.castSucc+lift g i k.succ) *
    (coord a b k.succ-coord a b k.castSucc) * base M i

theorem tile_bound (h : Traced K M a b g) (i : Fin 7) (k : Fin 6) :
    firstOrder M g a b i k ≤ 2 * area (tile M g a b i k) := by
  rw [tile,tri_area,sub_zero,sub_zero,
    abs_of_pos (vertex_pos h i Fin.castSucc_lt_succ),vertex_det]
  apply mul_le_mul_of_nonneg_right _ (h.order i).1.le
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((ordered h) Fin.castSucc_lt_succ).le)
  linarith only [mul_nonneg (lift_nonneg h i k.castSucc) (lift_nonneg h i k.succ)]

theorem sum_firstOrder (M : Shape) (g : Heights) (a b : ℝ) (i : Fin 7) :
    base M i + bonus M g a b i = ∑ k, firstOrder M g a b i k := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change base M i + bonus M g a b i =
    (1+0+g i 0)*(a-0)*base M i +
    ((1+g i 0+g i 1)*(b-a)*base M i +
    ((1+g i 1+g i 2)*(1/2-b)*base M i +
    ((1+g i 2+g i 3)*(1-b-1/2)*base M i +
    ((1+g i 3+g i 4)*(1-a-(1-b))*base M i +
      (1+g i 4+0)*(1-(1-a))*base M i))))
  unfold bonus high
  ring

theorem sum_area (h : Traced K M a b g) :
    (∑ i, ∑ k, area (tile M g a b i k)) ≤ area K := by
  let T := fun p : Fin 7 × Fin 6 => tile M g a b p.1 p.2
  have he : area (⋃ p, T p) = ∑ p, area (T p) :=
    measureReal_iUnion_fintype (tile_disjoint h) (fun _ => tri_measurable_all _ _ _)
      (fun _ => tri_finite _ _ _)
  rw [Fintype.sum_prod_type] at he
  rw [← show area (⋃ p, T p) = ∑ i, ∑ k, area (tile M g a b i k) from he]
  exact measureReal_mono (iUnion_subset (fun p => tile_subset h p.1 p.2))
    h.body.compact.measure_ne_top

end Fan

theorem Traced.area_bound (h : Traced K M a b g) :
    twice M + (∑ i, bonus M g a b i) ≤ 2 * area K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_area h) two_pos.le)
  rw [twice,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [sum_firstOrder,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => tile_bound h i k

end
end Pessimal.Near

