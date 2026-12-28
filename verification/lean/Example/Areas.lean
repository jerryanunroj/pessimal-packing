module

public import Example.Chords
public import Universal.Triangle

@[expose] public section

/- Exact center triangle areas and six-place numerical values in Figure 3. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

def upper (s : ℝ) : ℝ := Pessimal.area (tri 0 (V s) (W s))
def lower (s : ℝ) : ℝ := Pessimal.area (tri 0 (B s) (V s))
def gain (s : ℝ) : ℝ := sin (3*t)*s^2/2

theorem upper_det (s : ℝ) :
    Pessimal.det (V s) (W s)/2 = critical - C*s + gain s := by
  simp only [Pessimal.det,V,W,C,critical,gain]
  ring

theorem lower_det (s : ℝ) :
    Pessimal.det (B s) (V s)/2 = critical + C*s + gain s := by
  rw [B_eq]
  simp only [Pessimal.det,V,C,critical,gain]
  ring

theorem gain_nonneg (s : ℝ) : 0 ≤ gain s :=
  div_nonneg (mul_nonneg (by linarith [sin3_bounds]) (sq_nonneg s)) (by norm_num)

theorem gain_pos {s : ℝ} (hne : s ≠ 0) : 0 < gain s :=
  div_pos (mul_pos (by linarith [sin3_bounds]) (sq_pos_of_ne_zero hne)) (by norm_num)

variable {s : ℝ}

theorem F_value (hs : |s| ≤ 15/100) : F H (z s) = critical + gain s := by
  rw [F_extreme hs]
  simp [Pessimal.det,z,p,q,B_eq,V,W,critical,gain]
  ring

theorem F_pos (hs : |s| ≤ 15/100) : 0 < F H (z s) := by
  rw [F_value hs]
  exact add_pos_of_pos_of_nonneg critical_pos (gain_nonneg _)

theorem F_min (hs : |s| ≤ 15/100) : critical ≤ F H (z s) ∧ (F H (z s) = critical ↔ s = 0) := by
  rw [F_value hs]
  refine ⟨le_add_of_nonneg_right (gain_nonneg _),?_⟩
  constructor
  · intro he
    by_contra h
    linarith [gain_pos h]
  · rintro rfl; simp [gain]

theorem correction_bound (hs : |s| ≤ 15/100) : |C*s| < critical := by
  rw [abs_mul,abs_of_pos C_pos]
  exact (mul_le_mul C_bounds.2.le hs (abs_nonneg s) (by norm_num)).trans_lt
    (by linarith [critical_bounds.1])

theorem upper_pos (hs : |s| ≤ 15/100) : 0 < Pessimal.det (V s) (W s) := by
  linarith only [upper_det s,(abs_lt.mp (correction_bound hs)).2,gain_nonneg s]

theorem lower_pos (hs : |s| ≤ 15/100) : 0 < Pessimal.det (B s) (V s) := by
  linarith only [lower_det s,(abs_lt.mp (correction_bound hs)).1,gain_nonneg s]

theorem upper_area (hs : |s| ≤ 15/100) : upper s = critical - C*s + gain s := by
  have h := tri_area 0 (V s) (W s)
  rw [sub_zero,sub_zero,abs_of_pos (upper_pos hs)] at h
  unfold upper
  linarith only [h,upper_det s]

theorem lower_area (hs : |s| ≤ 15/100) : lower s = critical + C*s + gain s := by
  have h := tri_area 0 (B s) (V s)
  rw [sub_zero,sub_zero,abs_of_pos (lower_pos hs)] at h
  unfold lower
  linarith only [h,lower_det s]

theorem reverse_area (hs : |s| ≤ 15/100) : lower s = upper (-s) := by
  rw [lower_area hs,upper_area (by rwa [abs_neg])]
  unfold gain
  ring

theorem pair_mean (hs : |s| ≤ 15/100) :
    upper s + C*s = F H (z s) ∧ lower s - C*s = F H (z s) ∧
    (upper s + lower s)/2 = F H (z s) := by
  rw [upper_area hs,lower_area hs,F_value hs]
  constructor
  · ring
  · constructor <;> ring

/-- The uncorrected upper triangle loses area for every positive slide
    in the example. -/
theorem upper_lt (hs : |s| ≤ 15/100) (hp : 0 < s) : upper s < critical := by
  have h : sin (3*t)*s/2 < C := by
    have b := mul_le_mul (sin_le_one (3*t)) (abs_le.mp hs).2 hp.le (by norm_num)
    linarith only [b,C_bounds.1]
  rw [upper_area hs,gain]
  linarith only [mul_lt_mul_of_pos_right h hp]

/-- We use half-open fundamental parallelograms, with the same area
    as the corresponding closed parallelograms. -/
def inscribed (s : ℝ) : Set ℂ := translate (q s) (cell (z s) (p s-q s))

theorem inscribed_subset (hs : |s| ≤ 15/100) : inscribed s ⊆ H := by
  rintro _ ⟨_,⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩,rfl⟩
  have hp := (upper_section hs x).mpr ⟨hx,hx'.le⟩
  have hq := (lower_section hs x).mpr ⟨hx,hx'.le⟩
  have he := H_body.convex.add_smul_sub_mem hq hp (show y ∈ Icc (0:ℝ) 1 from ⟨hy,hy'.le⟩)
  rw [add_sub_add_right_eq_sub,add_assoc] at he
  exact he

theorem inscribed_area (hs : |s| ≤ 15/100) : Pessimal.area (inscribed s) = F H (z s) := by
  rw [inscribed,area_translate,cell_area,← F_extreme hs,abs_of_pos (F_pos hs)]

/-- n is the six-place decimal written as an integer number of millionths.
    The strict inequality rules out ties. -/
def Rounded (x : ℝ) (n : ℕ) : Prop := |10^6*x-n| < 1/2

def Row (s : ℝ) (a b f : ℕ) : Prop :=
  Rounded (upper s) a ∧ Rounded (lower s) b ∧ Rounded (F H (z s)) f

theorem C_precise : 3049581320/10^10 < C ∧ C < 3049581322/10^10 := by
  rw [C_eq]
  constructor <;> linarith [u_bounds.1,u_bounds.2,u2_bounds.1,u2_bounds.2]

theorem table :
    Row 0 1532675 1532675 1532675 ∧
    Row (3/100) 1523965 1542263 1533114 ∧
    Row (15/100) 1497900 1589387 1543643 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold Row
    rw [upper_area (by norm_num),lower_area (by norm_num),F_value (by norm_num)]
    simp only [Rounded,gain,abs_lt]
    norm_num
    repeat' constructor
    all_goals linarith only [critical_bounds.1,critical_bounds.2,C_precise.1,C_precise.2,
      sin3_interval.1,sin3_interval.2]

end
end Pessimal.Seven.Slide
