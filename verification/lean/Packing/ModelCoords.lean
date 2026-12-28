module

public import Packing.Weighted
import Mathlib.Tactic.FinCases

@[expose] public section

/- Moving the four free vertices in the nominal basis. -/
namespace Pessimal.Near.Basis7
noncomputable section
open Heptagon Filter Topology

def value (x : V) (p : P2) : ℂ := ⟨p.1.f x,p.2.f x⟩
def plane (x : V) (p : P2) : ℂ := e (value x p)
def realize (x : V) : Shape := fun i => plane x (model i)

theorem value_minus (x : V) (p q : P2) :
    value x (minus p q) = value x p - value x q := rfl

theorem value_times (x : V) (t : Expr) (p : P2) :
    value x (times t p) = t.f x • value x p := by
  apply Complex.ext <;> simp [value,times]

theorem plane_minus (x : V) (p q : P2) :
    plane x (minus p q) = plane x p - plane x q := by
  rw [plane,value_minus,map_sub]; rfl

theorem plane_times (x : V) (t : Expr) (p : P2) :
    plane x (times t p) = t.f x • plane x p := by
  rw [plane,value_times,map_smul]; rfl

theorem plane_det (x : V) (p q : P2) :
    det (plane x p) (plane x q) = 2*v*u * (skew p q).f x :=
  e_det _ _

theorem plane_dot (x : V) (p q : P2) :
    (dot2 p q).f x = 2 * scalar (plane x p) (plane x q) := by
  rw [plane,plane,e_scalar]
  simp only [dot2,value,Expr.f_add,Expr.f_mul,Expr.f_num,Expr.f_root]
  push_cast
  ring

def offset (x : V) (i : Fin 7) : ℂ :=
  match i with
  | 0 => 0
  | 1 => ⟨x 0,x 1⟩
  | 2 => 0
  | 3 => ⟨x 2,x 3⟩
  | 4 => ⟨x 4,x 5⟩
  | 5 => 0
  | 6 => ⟨x 6,x 7⟩

def coordinates (M : Shape) : V :=
  let p := fun i => e.symm (M i - m i)
  ![(p 1).re,(p 1).im,(p 3).re,(p 3).im,(p 4).re,(p 4).im,(p 6).re,(p 6).im]

theorem value_model (x : V) (i : Fin 7) :
    value x (model i) = xy i + offset x i := by
  fin_cases i
  all_goals apply Complex.ext <;> norm_num [value,model,xy,offset] <;> ring

theorem realize_apply (x : V) (i : Fin 7) : realize x i = m i + e (offset x i) := by
  rw [realize,plane,value_model,map_add,e_xy]

theorem realize_zero : realize 0 = m := by
  funext i
  rw [realize_apply]
  have he : offset 0 i = 0 := by fin_cases i <;> rfl
  rw [he,map_zero,add_zero]

theorem coordinates_m : coordinates m = 0 := by
  funext i
  fin_cases i <;> simp [coordinates]

theorem coordinates_continuous : Continuous coordinates := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coordinates] <;> fun_prop

theorem realize_coordinates {M : Shape}
    (h0 : M 0 = m 0) (h2 : M 2 = m 2) (h5 : M 5 = m 5) :
    realize (coordinates M) = M := by
  funext i
  rw [realize_apply]
  have he : offset (coordinates M) i = e.symm (M i - m i) := by
    fin_cases i
    · change (0:ℂ) = e.symm (M 0 - m 0)
      rw [h0,sub_self,map_zero]
    · rfl
    · change (0:ℂ) = e.symm (M 2 - m 2)
      rw [h2,sub_self,map_zero]
    · rfl
    · rfl
    · change (0:ℂ) = e.symm (M 5 - m 5)
      rw [h5,sub_self,map_zero]
    · rfl
  rw [he,ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel]

end
end Pessimal.Near.Basis7

