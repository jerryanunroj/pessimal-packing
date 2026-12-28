module

public import Heptagon.Asymptotic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/- One of seven triangular sectors. Its area is evaluated by integrating
   vertical slices, for both the open and closed boundary conventions. -/
namespace Heptagon
noncomputable section
open MeasureTheory Set

def rayWidth (x : ℝ) := x/u*v

def fanOpen : Set (ℝ × ℝ) :=
  {z | (0 ≤ z.1 ∧ z.1 < u) ∧ |z.2| < rayWidth z.1}

def fanClosed : Set (ℝ × ℝ) :=
  {z | (0 ≤ z.1 ∧ z.1 ≤ u) ∧ |z.2| ≤ rayWidth z.1}

theorem measurable_fanOpen : MeasurableSet fanOpen := by
  unfold fanOpen rayWidth
  exact ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
      (measurableSet_lt (f:=fun z : ℝ × ℝ => |z.2|) (g:=fun z => z.1/u*v)
        (by fun_prop) (by fun_prop))

theorem measurable_fanClosed : MeasurableSet fanClosed := by
  unfold fanClosed rayWidth
  exact ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)).inter
      (measurableSet_le (f:=fun z : ℝ × ℝ => |z.2|) (g:=fun z => z.1/u*v)
        (by fun_prop) (by fun_prop))

theorem fanOpen_volume : volume fanOpen = ENNReal.ofReal (u*v) := by
  let f := fun x : ℝ => -rayWidth x
  have eq : fanOpen = regionBetween f rayWidth (Ico 0 u) := by
    ext z
    simp only [fanOpen,regionBetween,mem_ofPred,mem_Ico,mem_Ioo,abs_lt,f]
  have h1 : Continuous f := by unfold f rayWidth; fun_prop
  have h2 : Continuous rayWidth := by unfold rayWidth; fun_prop
  have h3 (x : ℝ) (hx : x ∈ Ico 0 u) : f x ≤ rayWidth x :=
    neg_le_self (mul_nonneg (div_nonneg hx.1 u_pos.le) v_pos.le)
  have integ : ∫ x in Ico 0 u, (rayWidth-f) x = u*v := by
    have iden : rayWidth-f = fun x => (2*v/u)*x := by
      ext x
      simp only [Pi.sub_apply,rayWidth,f]
      ring
    rw [iden,integral_const_mul,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le u_pos.le,integral_id]
    have e := u_pos
    field_simp
    ring
  rw [eq,Measure.volume_eq_prod,volume_regionBetween_eq_integral
    (h1.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (h2.integrableOn_Icc.mono_set Ico_subset_Icc_self) measurableSet_Ico h3,integ]

theorem fanClosed_volume : volume fanClosed = ENNReal.ofReal (u*v) := by
  rw [← fanOpen_volume,Measure.volume_eq_prod,Measure.prod_apply measurable_fanClosed,
    Measure.prod_apply measurable_fanOpen]
  apply lintegral_congr_ae
  filter_upwards [Ico_ae_eq_Icc (a:=0) (b:=u) (μ:=volume)] with x hx
  by_cases h : x ∈ Ico 0 u
  · have h' : x ∈ Icc 0 u := hx.mp h
    have ec : Prod.mk x ⁻¹' fanClosed = Icc (-rayWidth x) (rayWidth x) := by
      ext y
      simp [fanClosed,abs_le,h'.1,h'.2]
    have eo : Prod.mk x ⁻¹' fanOpen = Ioo (-rayWidth x) (rayWidth x) := by
      ext y
      simp [fanOpen,abs_lt,h.1,h.2]
    rw [ec,eo,Real.volume_Icc,Real.volume_Ioo]
  · have h' : x ∉ Icc 0 u := by rw [← hx]; exact h
    have ec : Prod.mk x ⁻¹' fanClosed = ∅ := by
      ext y
      exact iff_of_false (fun e => h' e.1) (notMem_empty y)
    have eo : Prod.mk x ⁻¹' fanOpen = ∅ := by
      ext y
      exact iff_of_false (fun e => h e.1) (notMem_empty y)
    rw [ec,eo]

end
end Heptagon
