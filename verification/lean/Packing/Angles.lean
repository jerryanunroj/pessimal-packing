module

public import Packing.Horizontal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/- Angle inequalities and exact decimal comparisons in the model packing. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Real Set

private theorem angle_aux {x : ℝ} (hx : 85/100 < x) (hx' : x < 105/100) :
    2*t < arctan (Y/x) ∧ arctan (Y/x) < 3*t := by
  have h2 : 2*t ∈ Ioo (-(π/2)) (π/2) := by constructor <;> linarith [t_pos,t_seven]
  have h3 : 3*t ∈ Ioo (-(π/2)) (π/2) := by constructor <;> linarith [t_pos,t_seven]
  have hp : 0 < x := by linarith
  have ht : tan (2*t) < 4/3 := by
    rw [tan_eq_sin_div_cos,div_lt_iff₀ (cos_pos_of_mem_Ioo h2),sin_two_mul,cos_two_mul]
    change 2*v*u < 4/3*(2*u^2-1)
    linarith [u2_bounds.1,mul_le_mul v_bounds.2.le u_bounds.2.le u_pos.le (by norm_num)]
  have ht' : 3 < tan (3*t) := by
    rw [tan_eq_sin_div_cos,lt_div_iff₀ (cos_pos_of_mem_Ioo h3),cos_three_mul]
    change 3*(4*u^3-3*u) < sin (3*t)
    linarith [u_cubic,u_bounds.1,u2_bounds.2,sin3_bounds]
  rw [← strictMonoOn_tan.lt_iff_lt h2 (arctan_mem_Ioo _),
    ← strictMonoOn_tan.lt_iff_lt (arctan_mem_Ioo _) h3,tan_arctan]
  exact ⟨ht.trans ((lt_div_iff₀ hp).mpr (by linarith [Y_range.1])),
    lt_trans ((div_lt_iff₀ hp).mpr (by linarith [Y_range.2])) ht'⟩

theorem angle_model :
    2*t < arctan (Y/X) ∧ arctan (Y/X) < 3*t ∧
    2*t < arctan (Y/(d-X)) ∧ arctan (Y/(d-X)) < 3*t := by
  have ha := angle_aux (x := X) (by linarith [X_range]) (by linarith [X_range])
  exact ⟨ha.1,ha.2,angle_aux (by linarith [d_bounds,X_range]) (by linarith [d_bounds,X_range])⟩

private theorem mon_cubic {a b : ℝ} (ha : 4/5 ≤ a) (hb : 4/5 ≤ b)
    (h : 8*a^3-4*a^2-4*a+1 < 8*b^3-4*b^2-4*b+1) : a < b := by
  have hp : 0 < 8*(a^2+a*b+b^2)-4*(a+b)-4 := by
    nlinarith [sq_nonneg (a-4/5),sq_nonneg (b-4/5),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith : 0 < (b-a) * _) hp.le)

theorem u_digits :
    90096886790241912/100000000000000000 < u ∧
    u < 90096886790241913/100000000000000000 := by
  exact ⟨mon_cubic (by norm_num) u_rough.le (by rw [u_cubic]; norm_num),
    mon_cubic u_rough.le (by norm_num) (by rw [u_cubic]; norm_num)⟩

private theorem rho_decreasing {a b : ℝ} (ha : 4/5 ≤ a) (h : a < b) :
    2/97*(-111+492*b-356*b^2) < 2/97*(-111+492*a-356*a^2) := by
  have hneg : 492-356*(a+b) < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr h) hneg]

theorem density_digits :
    892690686126508/1000000000000000 < density ∧
    density < 892690686126509/1000000000000000 := by
  exact ⟨lt_trans (by norm_num) (rho_decreasing u_rough.le u_digits.2),
    lt_trans (rho_decreasing (by norm_num) u_digits.1) (by norm_num)⟩

end
end Pessimal.Seven

