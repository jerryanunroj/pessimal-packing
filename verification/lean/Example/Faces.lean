module

public import Example.Geometry

@[expose] public section

/- The two tilted contacts stay strictly between the adjacent
   vertices throughout the closed interval -0.15 ≤ s ≤ 0.15. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Real Heptagon.ShortEdge

theorem cross35 : cos (3*t)*sin (5*t) - sin (3*t)*cos (5*t) = sin (5*t) := by
  have e : sin (5*t-3*t) = sin (5*t) := by
    rw [show 5*t-3*t = π-5*t by linarith [t_seven],sin_pi_sub]
  rw [sin_sub] at e
  linarith

theorem contact3 (s : ℝ) : normal (3*t) (W s) = 2*u := by
  simp only [normal,W]
  linarith only [contact_left]

theorem contact5 (s : ℝ) : normal (5*t) (W s - V s) = 2*u := by
  simp only [normal,W,V,Complex.sub_re,Complex.sub_im]
  linarith only [contact_right,congrArg (fun a : ℝ => s*a) cross35]

theorem shift3 (s : ℝ) : tangent (3*t) (W s) = tangent (3*t) (W 0) + s := by
  simp only [tangent,W]
  linarith only [congrArg (fun a : ℝ => s*a) (sin_sq_add_cos_sq (3*t))]

theorem shift5 (s : ℝ) : tangent (5*t) (W s-V s) =
    tangent (5*t) (W 0-V 0) + s*(cos (2*t)-cos (5*t)) := by
  have e := cos_sub (5*t) (3*t)
  rw [show 5*t-3*t = 2*t by ring] at e
  simp only [tangent,W,V,Complex.sub_re,Complex.sub_im]
  linarith only [congrArg (fun a : ℝ => s*a) e]

theorem c5 : 62/100 ≤ -cos (5*t) ∧ -cos (5*t) ≤ 63/100 := by
  rw [cos_5t]
  constructor <;> linarith [u2_bounds.1,u2_bounds.2]

theorem s5 : 78/100 ≤ sin (5*t) ∧ sin (5*t) ≤ 79/100 := by
  rw [sin_5t]
  constructor
  · linarith [mul_le_mul v_bounds.1.le u_bounds.1.le (by norm_num) v_pos.le]
  · linarith [mul_le_mul v_bounds.2.le u_bounds.2.le u_pos.le (by norm_num)]

theorem tangent3_bound : |tangent (3*t) (W 0)| ≤ 7/10 := by
  have hl := mul_le_mul cos3_interval.1 Y_range.1.le (by norm_num)
    (show 0 ≤ cos (3*t) by linarith [cos3_interval.1])
  have hh := mul_le_mul cos3_interval.2 Y_range.2.le (by linarith [Y_range.1]) (by norm_num)
  have hx := mul_le_mul sin3_interval.1 X_range.1.le (by norm_num)
    (show 0 ≤ sin (3*t) by linarith [sin3_interval.1])
  have hy := mul_le_mul sin3_interval.2 X_range.2.le (by linarith [X_range.1]) (by norm_num)
  simp only [tangent,W,zero_mul,add_zero,sub_zero,abs_le]
  constructor <;> linarith only [hl,hh,hx,hy]

theorem tangent5_bound : |tangent (5*t) (W 0-V 0)| ≤ 4/10 := by
  have hl := mul_le_mul c5.1 Y_range.1.le (by norm_num) (show 0 ≤ -cos (5*t) by linarith [c5.1])
  have hh := mul_le_mul c5.2 Y_range.2.le (by linarith [Y_range.1]) (by norm_num)
  have hd : 85/100 ≤ d-X ∧ d-X ≤ 88/100 := by
    constructor <;> linarith [X_range.1,X_range.2,d_bounds.1,d_bounds.2]
  have hx := mul_le_mul s5.1 hd.1 (by norm_num) (show 0 ≤ sin (5*t) by linarith [s5.1])
  have hy := mul_le_mul s5.2 hd.2 (by linarith [hd.1]) (by norm_num)
  simp only [tangent,W,V,Complex.sub_re,Complex.sub_im,zero_mul,add_zero,sub_zero,abs_le]
  constructor <;> linarith only [hl,hh,hx,hy]

variable {s : ℝ}

theorem faceP (hs : |s| ≤ 15/100) : Face (3*t) (P s) := by
  refine ⟨side3,by rw [P,normal_half,contact3]; ring,?_⟩
  rw [P,tangent_half,shift3,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [v_bounds.1, abs_add_le (tangent (3*t) (W 0)) s,tangent3_bound,hs]

theorem facep (hs : |s| ≤ 15/100) : Face (5*t) (p s) := by
  refine ⟨side5,by rw [p,normal_half,contact5]; ring,?_⟩
  rw [p,tangent_half,shift5,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e : |cos (2*t) - cos (5*t)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [abs_cos_le_one (2*t),abs_cos_le_one (5*t)])
  have b := mul_le_mul hs e (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  linarith only [v_bounds.1,tangent5_bound,b,
    abs_add_le (tangent (5*t) (W 0-V 0)) (s*(cos (2*t)-cos (5*t)))]

theorem faceQ (hs : |s| ≤ 15/100) : Face (-(3*t)) (Q s) := by
  rw [Q_eq]
  exact (faceP (by rwa [abs_neg])).reflect

theorem faceq (hs : |s| ≤ 15/100) : Face (-(5*t)) (q s) := by
  rw [q_eq]
  exact (facep (by rwa [abs_neg])).reflect

theorem z_pos (hs : |s| ≤ 15/100) : 0 < normal (3*t) (z s) := by
  have b := mul_le_mul (abs_sin_le_one (3*t)) hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at b
  have a := mul_le_mul cos3_interval.1 d_bounds.1.le (by norm_num)
    (show 0 ≤ cos (3*t) by linarith [cos3_interval.1])
  rw [z,normal_half]
  change 0 < (cos (3*t)*d+sin (3*t)*s)/2
  linarith only [a,b.1]

theorem z_neg (hs : |s| ≤ 15/100) : normal (5*t) (z s) < 0 := by
  have b := mul_le_mul (abs_sin_le_one (5*t)) hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at b
  have a := mul_le_mul c5.1 d_bounds.1.le (by norm_num)
    (show 0 ≤ -cos (5*t) by linarith [c5.1])
  rw [z,normal_half]
  change (cos (5*t)*d+sin (5*t)*s)/2 < 0
  linarith only [a,b.2]

end
end Pessimal.Seven.Slide
