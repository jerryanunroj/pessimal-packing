module

public import Heptagon.FanArea
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/- Identify the Euclidean plane with the complex numbers for the area
   calculation. The axes of chart j put side j on the line x = u. -/
namespace Heptagon
noncomputable section
open MeasureTheory Real

def Pt.asC (p : Pt) : ℂ := ⟨p.x,p.y⟩
def toPt (z : ℂ) : Pt := ⟨z.re,z.im⟩
@[simp] theorem toPt_asC (p : Pt) : toPt p.asC = p := rfl
@[simp] theorem asC_toPt (z : ℂ) : (toPt z).asC = z := rfl

def idx : Finset ℤ := Finset.Icc 0 6

def axes (w : ℝ) (p : Pt) (j : ℤ) (z : ℂ) : ℝ × ℝ :=
  let x := z.re-p.x
  let y := z.im-p.y
  let a := -w+j*(2*t)
  (x*cos a-y*sin a,x*sin a+y*cos a)

def openCopy (w : ℝ) (p : Pt) := {z : ℂ | interiorAt w p (toPt z)}
def closedCopy (w : ℝ) (p : Pt) := {z : ℂ | ∀ j : ℤ, (axes w p j z).1 ≤ u}

variable {w : ℝ} {p : Pt} {i j : ℤ} {z : ℂ}

theorem idx_card : idx.card = 7 := by norm_num [idx,Int.card_Icc]

theorem axes_preserves (w : ℝ) (p : Pt) (j : ℤ) : MeasurePreserving (axes w p j) := by
  let a := -w+j*(2*t)
  have iden : axes w p j = Complex.measurableEquivRealProd ∘
      (rotation (Circle.exp a)) ∘ (fun z => z-p.asC) := by
    funext z
    simp only [Function.comp_apply,Complex.measurableEquivRealProd_apply,rotation_apply,
      Circle.coe_exp,Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.sub_re,Complex.sub_im,Pt.asC,axes,a]
    apply Prod.ext <;> dsimp <;> ring
  rw [iden]
  exact Complex.volume_preserving_equiv_real_prod.comp
    ((rotation _).measurePreserving.comp (measurePreserving_sub_right volume p.asC))

theorem axes_step (w : ℝ) (p : Pt) (j k : ℤ) (z : ℂ) :
    (axes w p (j+k) z).1 =
      (axes w p j z).1*cos (k*(2*t)) - (axes w p j z).2*sin (k*(2*t)) := by
  dsimp only [axes]
  rw [Int.cast_add,show -w+((j:ℝ)+k)*(2*t) = -w+j*(2*t)+k*(2*t) by ring,
    Real.cos_add,Real.sin_add (-w+j*(2*t))]
  ring

theorem axes_mod (w : ℝ) (p : Pt) (j : ℤ) (z : ℂ) :
    axes w p j z = axes w p (j%7) z := by
  have rem : (((j%7:ℤ):ℝ)+7*((j/7:ℤ):ℝ)) = j := by
    exact_mod_cast Int.emod_add_mul_ediv j 7
  have eq : -w+j*(2*t) = -w+((j%7:ℤ):ℝ)*(2*t)+((j/7:ℤ):ℝ)*(2*π) := by
    rw [← t_seven]
    linarith [congrArg (fun x : ℝ => x*t) rem]
  dsimp only [axes]
  rw [eq,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem idx_mod (j : ℤ) : j%7 ∈ idx := by
  rw [idx,Finset.mem_Icc]
  omega

theorem axes_neq (hi : i ∈ idx) (hj : j ∈ idx) (ne : i ≠ j) :
    sin (((j-i:ℤ):ℝ)*(2*t)) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp h
  have iden : (7*(k:ℝ))*t = (2*(((j-i:ℤ):ℝ)))*t := by
    rw [← t_seven] at hk
    linarith
  have eq : 7*k = 2*(j-i) := by exact_mod_cast mul_right_cancel₀ t_pos.ne' iden
  rw [idx,Finset.mem_Icc] at hi hj
  omega

theorem openCopy_def : z ∈ openCopy w p ↔ ∀ j : ℤ, (axes w p j z).1 < u := Iff.rfl

theorem copy_subset (w : ℝ) (p : Pt) : openCopy w p ⊆ closedCopy w p :=
  fun _ h j => (h j).le

theorem openCopy_finite (w : ℝ) (p : Pt) :
    openCopy w p = ⋂ j ∈ idx, {z | (axes w p j z).1 < u} := by
  ext z
  simp only [openCopy_def,Set.mem_iInter,Set.mem_ofPred]
  refine ⟨fun h j _ => h j,fun h j => ?_⟩
  rw [axes_mod w p j]
  exact h _ (idx_mod j)

theorem closedCopy_finite (w : ℝ) (p : Pt) :
    closedCopy w p = ⋂ j ∈ idx, {z | (axes w p j z).1 ≤ u} := by
  ext z
  simp only [closedCopy,Set.mem_iInter,Set.mem_ofPred]
  refine ⟨fun h j _ => h j,fun h j => ?_⟩
  rw [axes_mod w p j]
  exact h _ (idx_mod j)

theorem axes_cont (w : ℝ) (p : Pt) (j : ℤ) : Continuous (fun z => (axes w p j z).1) := by
  dsimp only [axes]
  fun_prop

theorem openCopy_isOpen (w : ℝ) (p : Pt) : IsOpen (openCopy w p) := by
  rw [openCopy_finite]
  exact isOpen_biInter_finset (fun _ _ => isOpen_lt (axes_cont _ _ _) continuous_const)

theorem closedCopy_isClosed (w : ℝ) (p : Pt) : IsClosed (closedCopy w p) := by
  rw [closedCopy_finite]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (axes_cont _ _ _) continuous_const

end
end Heptagon
