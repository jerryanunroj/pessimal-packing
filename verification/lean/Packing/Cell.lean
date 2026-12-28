module

public import Packing.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- Area of a linear image and of a half-open plane parallelogram. -/
namespace Pessimal
noncomputable section
open Set Metric MeasureTheory

theorem linearMap_det (f : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det f = det (f 1) (f Complex.I) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,det,mul_comm]

theorem area_linearMap_image (f : ℂ →ₗ[ℝ] ℂ) (K : Set ℂ) :
    area (f '' K) = |det (f 1) (f Complex.I)| * area K := by
  unfold area Measure.real
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), linearMap_det]

theorem area_linear_image (e : ℂ ≃ₗ[ℝ] ℂ) (K : Set ℂ) :
    area (e '' K) = |det (e 1) (e Complex.I)| * area K :=
  area_linearMap_image e.toLinearMap K

def columns (a b : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun w := w.re • a + w.im • b
  map_add' u v := by simp only [Complex.add_re,Complex.add_im,add_smul]; abel
  map_smul' r w := by simp [smul_add,mul_assoc]

@[simp] theorem columns_apply (a b w : ℂ) : columns a b w = w.re • a + w.im • b := rfl

@[simp] theorem columns_det (a b : ℂ) : LinearMap.det (columns a b) = det a b := by
  simp [linearMap_det]

def cell (a b : ℂ) : Set ℂ :=
  {w | ∃ x ∈ Ico (0:ℝ) 1, ∃ y ∈ Ico (0:ℝ) 1, w = x • a + y • b}

def unitCell : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)

theorem mem_unitCell {w : ℂ} :
    w ∈ unitCell ↔ w.re ∈ Ico (0:ℝ) 1 ∧ w.im ∈ Ico (0:ℝ) 1 := Iff.rfl

theorem cell_eq_image (a b : ℂ) : cell a b = columns a b '' unitCell := by
  ext w
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨⟨x,y⟩,mem_unitCell.mpr ⟨hx,hy⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.re,(mem_unitCell.mp hu).1,u.im,(mem_unitCell.mp hu).2,rfl⟩

theorem area_unitCell : area unitCell = 1 := by
  have mt : MeasurableSet (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Ico
  unfold area Measure.real unitCell
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage mt.nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico]
  simp

theorem cell_area (a b : ℂ) : area (cell a b) = |det a b| := by
  rw [cell_eq_image,area_linearMap_image,area_unitCell]
  simp

theorem area_cell (a b : ℂ) (_h : det a b ≠ 0) :
    area {w | ∃ x ∈ Ico (0:ℝ) 1, ∃ y ∈ Ico (0:ℝ) 1, w = x • a + y • b} = |det a b| :=
  cell_area a b

end
end Pessimal

