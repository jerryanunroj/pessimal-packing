module

public import Heptagon.DiskArea

@[expose] public section

/- Covered area is the Lebesgue measure of the union of closed copies.
   Both limits below allow an arbitrary moving observation center.
   No measurability condition on that choice of center is needed. -/
namespace Heptagon
noncomputable section
open MeasureTheory Real Metric Filter Topology

variable {R : ℝ}

def PlanePacking.fraction (A : PlanePacking) (D : Set ℂ) : ℝ :=
  volume.real (A.covered ∩ D) / volume.real D

theorem PlanePacking.nonnegative (A : PlanePacking) (D : Set ℂ) : 0 ≤ A.fraction D :=
  div_nonneg measureReal_nonneg measureReal_nonneg

def PlanePacking.upperDensity (A : PlanePacking) (c : ℝ → ℂ) : ℝ :=
  limsup (fun R => A.fraction (closedBall (c R) R)) atTop

def PlanePacking.upperSquare (A : PlanePacking) (c : ℝ → ℂ) : ℝ :=
  limsup (fun R => A.fraction (square (c R) R)) atTop

theorem PlanePacking.squareFraction (A : PlanePacking) (c : ℂ) (hr : 0 < R) :
    A.fraction (square c R) ≤ (1+5/R)^2*density := by
  rw [fraction,measureReal_def,measureReal_def,square_volume c hr.le,
    ENNReal.toReal_ofReal (by positivity),div_le_iff₀ (by positivity : 0 < 4*R^2)]
  have hd := density_pos
  apply (ENNReal.toReal_le_of_le_ofReal (by positivity) (A.covered_upper c hr.le)).trans_eq
  field_simp

theorem squareFraction_lower (c : ℂ) (hr : 3 ≤ R) :
    (1+(-3)/R)^2*density ≤ attaining.fraction (square c R) := by
  have hp : 0 < R := by linarith
  have fin : volume (attaining.covered ∩ square c R) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_right
      (by rw [square_volume c hp.le]; exact ENNReal.ofReal_ne_top)
  rw [PlanePacking.fraction,measureReal_def,measureReal_def,square_volume c hp.le,
    ENNReal.toReal_ofReal (by positivity),le_div_iff₀ (by positivity : 0 < 4*R^2)]
  apply le_trans _ ((ENNReal.ofReal_le_iff_le_toReal fin).mp (covered_lower c hr))
  apply le_of_eq
  field_simp
  ring

def diskFactor (a b R : ℝ) := (1+a/√R)^2*density*(1+b/√R)^2

private theorem disk_identity (a b : ℝ) (hr : 0 < R) :
    4*(√R)^2*(diskFactor a b R * (π*R^2)) =
      4*(√R+a)^2*density * (π*(R+b*√R)^2) := by
  let L := √R
  have hl : 0 < L := Real.sqrt_pos_of_pos hr
  have eq : R = L^2 := (Real.sq_sqrt hr.le).symm
  change 4*L^2*((1+a/L)^2*density*(1+b/L)^2 * (π*R^2)) =
    4*(L+a)^2*density * (π*(R+b*L)^2)
  rw [eq]
  field_simp

theorem PlanePacking.diskFraction (A : PlanePacking) (c : ℂ) (hr : 0 < R) :
    A.fraction (closedBall c R) ≤ diskFactor 5 2 R := by
  rw [fraction,measureReal_def,measureReal_def,disk_volume c hr.le,
    ENNReal.toReal_ofReal (by positivity),div_le_iff₀ (by positivity : 0 < π*R^2)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(√R)^2 by positivity)
  rw [disk_identity _ _ hr]
  exact A.disk_upper c hr.le (Real.sqrt_nonneg _)

theorem diskFraction_lower (c : ℂ) (hr : 9 ≤ R) :
    diskFactor (-3) (-2) R ≤ attaining.fraction (closedBall c R) := by
  have hp : 0 < R := by linarith
  have hl : 3 ≤ √R := Real.le_sqrt_of_sq_le (by linarith)
  have h : 2*√R ≤ R := by nlinarith [Real.sq_sqrt hp.le]
  rw [PlanePacking.fraction,measureReal_def,measureReal_def,disk_volume c hp.le,
    ENNReal.toReal_ofReal (by positivity),le_div_iff₀ (by positivity : 0 < π*R^2)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(√R)^2 by positivity)
  rw [disk_identity _ _ hp,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg]
  exact disk_lower c hl h

theorem diskFactor_tendsto (a b : ℝ) : Tendsto (diskFactor a b) atTop (𝓝 density) := by
  have h : Tendsto (fun R : ℝ => b/√R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h1 := (negligible a).comp Real.tendsto_sqrt_atTop
  unfold diskFactor
  simpa [Function.comp_def] using
    h1.mul (((tendsto_const_nhds (x:=(1:ℝ))).add h).pow 2)

theorem PlanePacking.square_area_upper (A : PlanePacking) (c : ℝ → ℂ) :
    A.upperSquare c ≤ density := by
  unfold upperSquare
  apply le_trans _ (negligible 5).limsup_eq.le
  exact limsup_le_limsup ((eventually_gt_atTop (0:ℝ)).mono fun R h => A.squareFraction (c R) h)
    (isCoboundedUnder_le_of_le _ (fun _ => A.nonnegative _)) (negligible 5).isBoundedUnder_le

theorem square_area_attained (c : ℝ → ℂ) :
    Tendsto (fun R => attaining.fraction (square (c R) R)) atTop (𝓝 density) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (negligible (-3)) (negligible 5)
  · exact (eventually_ge_atTop (3:ℝ)).mono fun R h => squareFraction_lower (c R) h
  · exact (eventually_gt_atTop (0:ℝ)).mono fun R h => attaining.squareFraction (c R) h

theorem square_area_optimal (c : ℝ → ℂ) :
    IsGreatest (Set.range (fun A : PlanePacking => A.upperSquare c)) density :=
  ⟨⟨attaining,(square_area_attained c).limsup_eq⟩,by
    rintro _ ⟨A,rfl⟩
    exact A.square_area_upper c⟩

theorem PlanePacking.density_upper (A : PlanePacking) (c : ℝ → ℂ) :
    A.upperDensity c ≤ density := by
  unfold upperDensity
  apply le_trans _ (diskFactor_tendsto 5 2).limsup_eq.le
  exact limsup_le_limsup ((eventually_gt_atTop (0:ℝ)).mono fun R h => A.diskFraction (c R) h)
    (isCoboundedUnder_le_of_le _ (fun _ => A.nonnegative _))
    (diskFactor_tendsto 5 2).isBoundedUnder_le

theorem density_attained (c : ℝ → ℂ) :
    Tendsto (fun R => attaining.fraction (closedBall (c R) R)) atTop (𝓝 density) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (diskFactor_tendsto (-3) (-2)) (diskFactor_tendsto 5 2)
  · exact (eventually_ge_atTop (9:ℝ)).mono fun R h => diskFraction_lower (c R) h
  · exact (eventually_gt_atTop (0:ℝ)).mono fun R h => attaining.diskFraction (c R) h

theorem density_optimal (c : ℝ → ℂ) :
    IsGreatest (Set.range (fun A : PlanePacking => A.upperDensity c)) density :=
  ⟨⟨attaining,(density_attained c).limsup_eq⟩,by
    rintro _ ⟨A,rfl⟩
    exact A.density_upper c⟩

theorem heptagon_density (c : ℝ → ℂ) :
    sSup (Set.range (fun A : PlanePacking => A.upperDensity c)) =
      2/97 * (-111+492*Real.cos (Real.pi/7)-356*Real.cos (Real.pi/7)^2) :=
  (density_optimal c).csSup_eq

end
end Heptagon
