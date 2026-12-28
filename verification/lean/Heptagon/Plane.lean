module

public import Heptagon.Contact
public import Heptagon.Long

@[expose] public section

namespace Heptagon
noncomputable section
open Real

@[ext] structure Pt where
  x : ℝ
  y : ℝ
deriving DecidableEq

def d2 (p q : Pt) := (q.x-p.x)^2+(q.y-p.y)^2
def len (p q : Pt) := √(d2 p q)
def det (p q : Pt) := p.x*q.y-p.y*q.x
def turn (p q r : Pt) := (q.x-p.x)*(r.y-p.y)-(q.y-p.y)*(r.x-p.x)
def inner (p q r : Pt) := (q.x-p.x)*(r.x-p.x)+(q.y-p.y)*(r.y-p.y)
def pointSize (p : Pt) := p.x^2+p.y^2

theorem turn_cycle (p q r : Pt) : turn q r p = turn p q r := by unfold turn; ring
theorem turn_rev (p q r : Pt) : turn q p r = -turn p q r := by unfold turn; ring
theorem turn_swap (p q r : Pt) : turn p r q = -turn p q r := by unfold turn; ring
theorem shoelace (p q r : Pt) : turn p q r = det p q + det q r + det r p := by
  unfold turn det
  ring
theorem det_rev (p q : Pt) : det q p = -det p q := by unfold det; ring

@[simp] theorem turn_112 (p q : Pt) : turn p p q = 0 := by simp [turn]
@[simp] theorem turn_121 (p q : Pt) : turn p q p = 0 := by simp [turn]
@[simp] theorem turn_122 (p q : Pt) : turn p q q = 0 := by unfold turn; ring
theorem turn_ne {p q r : Pt} (h : 0 < turn p q r) : p ≠ q ∧ q ≠ r ∧ r ≠ p :=
  ⟨fun e => by simp [e] at h, fun e => by simp [e] at h, fun e => by simp [e] at h⟩
theorem inner_sq (p q r : Pt) : 2*inner p q r = d2 p q+d2 p r-d2 q r := by
  unfold inner d2
  ring

theorem d2_nonneg (p q : Pt) : 0 ≤ d2 p q := by unfold d2; positivity
theorem d2_symm (p q : Pt) : d2 p q = d2 q p := by unfold d2; ring
@[simp] theorem d2_self (p : Pt) : d2 p p = 0 := by simp [d2]

theorem d2_pos {p q : Pt} (h : p ≠ q) : 0 < d2 p q := by
  apply lt_of_le_of_ne (d2_nonneg p q)
  intro e
  unfold d2 at e
  have hx : (q.x-p.x)^2 = 0 := by linarith [sq_nonneg (q.x-p.x),sq_nonneg (q.y-p.y)]
  have hy : (q.y-p.y)^2 = 0 := by linarith [sq_nonneg (q.y-p.y)]
  exact h (Pt.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)).symm
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)).symm)

theorem len_sq (p q : Pt) : len p q ^ 2 = d2 p q := Real.sq_sqrt (d2_nonneg _ _)
theorem len_pos {p q : Pt} (h : p ≠ q) : 0 < len p q := Real.sqrt_pos_of_pos (d2_pos h)
theorem len_nonneg (p q : Pt) : 0 ≤ len p q := Real.sqrt_nonneg _
theorem len_symm (p q : Pt) : len p q = len q p := by rw [len,len,d2_symm]

theorem d2_triangle (p q r : Pt) : d2 p q ≤ 2*(d2 p r+d2 q r) := by
  unfold d2
  linarith [sq_nonneg (2*r.x-p.x-q.x),sq_nonneg (2*r.y-p.y-q.y)]

theorem exists_direction {x y l : ℝ} (hl : 0 < l) (hs : l^2 = x^2+y^2) :
    ∃ z : ℝ, x = l*cos z ∧ y = l*sin z := by
  have hx : |x| ≤ l := abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) hl.le
  have hw : |x/l| ≤ 1 := by
    rw [abs_div,abs_of_pos hl]
    exact (div_le_one hl).mpr hx
  let A := Real.arccos (x/l)
  have cA : cos A = x/l := Real.cos_arccos (abs_le.mp hw).1 (abs_le.mp hw).2
  have sA : sin A = |y/l| := by
    apply (sq_eq_sq₀ (by unfold A; rw [Real.sin_arccos]; exact Real.sqrt_nonneg _)
      (abs_nonneg _)).mp
    rw [sq_abs,Real.sin_sq,cA]
    field_simp
    linarith
  rcases le_total 0 (y/l) with h|h
  · refine ⟨A,?_,?_⟩
    · rw [cA,mul_div_cancel₀ _ hl.ne']
    · rw [sA,abs_of_nonneg h,mul_div_cancel₀ _ hl.ne']
  · refine ⟨-A,?_,?_⟩
    · rw [Real.cos_neg,cA,mul_div_cancel₀ _ hl.ne']
    · rw [Real.sin_neg,sA,abs_of_nonpos h,neg_neg,mul_div_cancel₀ _ hl.ne']

def arg (p q : Pt) : ℝ :=
  if h : p = q then 0 else
    Classical.choose (exists_direction (len_pos h) (show len p q^2 =
      (q.x-p.x)^2+(q.y-p.y)^2 from len_sq p q))

theorem arg_eq {p q : Pt} (h : p ≠ q) :
    q.x-p.x = len p q*cos (arg p q) ∧ q.y-p.y = len p q*sin (arg p q) := by
  unfold arg
  simp only [dite_eq_right h]
  exact Classical.choose_spec (exists_direction (len_pos h) (show len p q^2 =
      (q.x-p.x)^2+(q.y-p.y)^2 from len_sq p q))

theorem arg_reverse {p q : Pt} (h : p ≠ q) : Same (arg q p) (arg p q+π) := by
  obtain ⟨h1,h2⟩ := arg_eq h
  obtain ⟨k1,k2⟩ := arg_eq h.symm
  rw [len_symm q p] at k1 k2
  have hh : cos (arg q p) = -cos (arg p q) := by
    apply mul_left_cancel₀ (len_pos h).ne'
    linarith
  have hk : sin (arg q p) = -sin (arg p q) := by
    apply mul_left_cancel₀ (len_pos h).ne'
    linarith
  have he : cos (arg q p-(arg p q+π)) = 1 := by
    rw [Real.cos_sub,hh,hk,Real.cos_add_pi,Real.sin_add_pi]
    linarith [Real.sin_sq_add_cos_sq (arg p q)]
  obtain ⟨k,hk'⟩ := (Real.cos_eq_one_iff _).mp he
  refine ⟨7*k,?_⟩
  push_cast
  linarith [congrArg (fun b : ℝ => (k:ℝ)*b) t_seven]

end
end Heptagon
