module

public import Heptagon.Envelope
public import Packing.Angles

@[expose] public section

/- Numerical details in Sections 2, 4 and 5. These are the entries in
   the article, beside the slightly different rational bounds used in
   the general triangle proof. -/
namespace Pessimal.Manuscript
noncomputable section
open Real Heptagon

def h := √(m^2 + 68/165)

def triangle (L a b : ℝ) := √(heron (L^2) (a^2) (b^2)) / 4

theorem model_digits :
    103292/100000 < X ∧ X < 103293/100000 ∧
    161252/100000 < Y ∧ Y < 161253/100000 ∧
    153267544/100000000 < critical ∧ critical < 153267545/100000000 := by
  have e : 2*critical = (1+u)*Y := by rw [critical,d]; ring
  have lo := mul_lt_mul_of_pos_right u_bounds.1 (by linarith [Seven.Y_range] : 0 < Y)
  have hi := mul_lt_mul_of_pos_right u_bounds.2 (by linarith [Seven.Y_range] : 0 < Y)
  unfold X
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [e,lo,hi,u_bounds.1,u_bounds.2,u2_bounds.1,u2_bounds.2,
      critical_bounds.1,critical_bounds.2]

private theorem m2 : 32469796/10000000 < m^2 ∧ m^2 < 32469797/10000000 := by
  unfold m
  constructor <;> linarith only [u2_bounds.1,u2_bounds.2]

private theorem h2 : h^2 = m^2 + 68/165 := Real.sq_sqrt (by positivity)

theorem cap_endpoints : cap m = 0 ∧ cap h = 68/1000 ∧ cap cut = 68/1000 := by
  norm_num [cap,h2,cut,min_def]
  intro hlt
  linarith [m2.2]

theorem penalty_kink {x : ℝ} (hx : 0 ≤ x) : cap x = 68/1000 ↔ h ≤ x := by
  rw [← sq_le_sq₀ (show 0 ≤ h from sqrt_nonneg _) hx,h2,cap]
  rw [show (68:ℝ)/1000 = 17/250 by norm_num,min_eq_left_iff]
  constructor <;> intro ht <;> linarith

private theorem lower {L a b u : ℝ} (hu : (4*u)^2 < heron (L^2) (a^2) (b^2)) :
    u < triangle L a b := by
  rw [triangle,lt_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  exact lt_sqrt_of_sq_lt hu

/-- Both rows of Table 1. -/
theorem endpoint_table :
    15340/10000 < triangle cut m m - cap m - cap m ∧
    15343/10000 < triangle cut m h - cap m - cap h ∧
    15383/10000 < triangle cut h h - cap h - cap h ∧
    15512/10000 < triangle long m m - cap m - cap m ∧
    16139/10000 < triangle long m h - cap m - cap h ∧
    16730/10000 < triangle long h h - cap h - cap h := by
  simp only [cap_endpoints.1,cap_endpoints.2.1,lt_sub_iff_add_lt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply lower <;> simp only [heron,h2,cut,long] <;>
    linarith only [m2.1]

/-- Section 5, if two sides are at the cutoff. -/
theorem two_at_cut :
    15630/10000 < triangle cut cut m - cap cut - cap cut - cap m ∧
    15733/10000 < triangle cut cut h - cap cut - cap cut - cap h := by
  have p := (sq_lt_sq₀ (sq_nonneg _) (by norm_num)).mpr m2.2
  simp only [cap_endpoints.1,cap_endpoints.2.1,cap_endpoints.2.2,lt_sub_iff_add_lt]
  constructor <;> apply lower <;> simp only [heron,h2,cut] <;> linarith only [m2.1,p]

end
end Pessimal.Manuscript
