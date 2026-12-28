module

public import Packing.ModelCoords
import Mathlib.Tactic.Module

@[expose] public section

/- Correspondence between the denominator-cleared polynomial and the
geometric loss. The two coordinates use the nominal oblique basis. -/
namespace Pessimal.Near.Basis7
noncomputable section
open Heptagon Filter Topology

theorem sum7_eval (f : Fin 7 → Expr) (x : V) :
    (sum7 f).f x = ∑ i, (f i).f x := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem edge_eval (x : V) (i : Fin 7) : plane x (edge i) = side (realize x) i := by
  rw [edge,plane_minus]; rfl

theorem wedge_eval (x : V) (i : Fin 7) :
    base (realize x) i = 2*v*u * (wedge i).f x :=
  plane_det _ _ _

theorem twice_eval (x : V) :
    twice (realize x) = 2*v*u * (sum7 wedge).f x := by
  simp only [twice,wedge_eval,sum7_eval,Finset.mul_sum]

theorem up_eval (x : V) (i : Fin 7) :
    denT (realize x) i = 2*v*u * (up i).f x := by
  rw [denT,← edge_eval,← edge_eval,plane_det]; rfl

theorem down_eval (x : V) (i : Fin 7) :
    denB (realize x) i = 2*v*u * (down i).f x := by
  rw [denB,← edge_eval,← edge_eval,plane_det]; rfl

theorem span_eval (x : V) (i : Fin 7) :
    plane x (span i) = (2:ℝ) • (realize x i - ray (realize x) (i+3) (1/2)) := by
  rw [span,plane_minus,plane_minus,plane_times,Expr.f_num,ray,mix,
    show i+3+1 = i+4 by rw [add_assoc]; rfl]
  unfold realize
  push_cast
  module

private theorem scalar_double (x y : ℂ) :
    2 * scalar ((2:ℝ) • x) y = 4 * scalar x y := by
  simp only [scalar,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem direction_eq (x y z : ℂ) (t : ℝ) :
    (14:ℝ) • ((2:ℝ) • (x - mix y z (1/2))) -
        ((c*c+3*c+4) * (4*t)) • (z-y) =
    (56:ℝ) • ((1/2:ℝ) • (x - mix y z (1/2+(c^2+3*c+4)/7*t))) := by
  unfold mix
  module

theorem scaledChord_eval (x : V) (i : Fin 7) :
    plane x (scaledChord i) = (56:ℝ) • w (realize x) i := by
  rw [scaledChord,plane_minus,plane_times,plane_times,Expr.f_num,Expr.f_mul,plane_dot,
    span_eval,edge_eval,scalar_double]
  simp only [Expr.f_add,Expr.f_mul,Expr.f_root,Expr.f_num]
  push_cast
  rw [w,trial,tilt,ray,ray,side,show i+3+1 = i+4 by rw [add_assoc]; rfl]
  exact direction_eq _ _ _ _

theorem cross_eval (x : V) (i j : Fin 7) :
    det (w (realize x) i) (side (realize x) (i+j)) = 2*v*u*(cross i j).f x / 56 := by
  have he := plane_det x (scaledChord i) (edge (i+j))
  rw [scaledChord_eval,edge_eval] at he
  have hh (y z : ℂ) : det ((56:ℝ) • y) z = 56 * det y z := by
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [hh] at he
  unfold cross
  linarith only [he]


private theorem clear_row {C T B : ℝ} (hC : C ≠ 0) (hT : T ≠ 0) (hB : B ≠ 0)
    (S r p q y z h j k l : ℝ) :
    let A := -(C*q/56)/(C*T)
    let A' := C*p/56/(C*T)
    let D := -(C*y/56)/(C*B)
    let D' := C*z/56/(C*B)
    304192*T*B*(C*S - 4*(2*r/97) *
      ((A*(C*h) + A'*(C*j) + D*(C*l) + D'*(C*k)) -
       (A*(C*p/56) + D*(C*z/56)))) =
    C*(304192*T*B*S - 8*r *
      (B*(p*56*j - q*(56*h-p)) + T*(z*56*k - y*(56*l-z)))) := by
  dsimp
  field_simp
  ring

theorem row_eval (x : V) (i : Fin 7)
    (ht : (up i).f x ≠ 0) (hb : (down i).f x ≠ 0) :
    304192*(up i).f x*(down i).f x * loss (realize x) i = 2*v*u*(row i).f x := by
  simp only [loss,score,linear,quad,topA,topB,lowA,lowB,twice_eval,wedge_eval,cross_eval,
    up_eval,down_eval,row,upScore,downScore,Expr.f_sub,Expr.f_mul,Expr.f_add,Expr.f_num,
    Expr.f_root,density_eq]
  push_cast
  rw [show (246:ℝ)*c*c = 246*c^2 by ring]
  exact clear_row (mul_pos (mul_pos two_pos v_pos) u_pos).ne' ht hb _ _ _ _ _ _ _ _ _ _

theorem up_zero (i : Fin 7) : (up i).f 0 = 2-c := by
  have he := up_eval 0 i
  rw [realize_zero,denT_m] at he
  exact mul_left_cancel₀ (mul_pos (mul_pos two_pos v_pos) u_pos).ne' he.symm

theorem down_zero (i : Fin 7) : (down i).f 0 = 2-c := by
  have he := down_eval 0 i
  rw [realize_zero,denB_m] at he
  exact mul_left_cancel₀ (mul_pos (mul_pos two_pos v_pos) u_pos).ne' he.symm

theorem weight_zero (i : Fin 7) : (weight i).f 0 = 4 := by
  simp [weight]

def multiplier (x : V) (i : Fin 7) : ℝ :=
  (weight i).f x * (up i).f x * (down i).f x / (4*(2-c)^2)

theorem multiplier_continuous (i : Fin 7) :
    Continuous (fun x => multiplier x i) :=
  (((weight i).continuous.mul (up i).continuous).mul (down i).continuous).div_const _

theorem c_lt : c < 2 := by linarith only [bounds.2]

theorem multiplier_zero (i : Fin 7) : multiplier 0 i = 1 := by
  rw [multiplier,up_zero,down_zero,weight_zero]
  have h : 0 < 2-c := sub_pos.mpr c_lt
  field_simp

theorem multiplier_identity (x : V) (i : Fin 7)
    (ht : (up i).f x ≠ 0) (hb : (down i).f x ≠ 0) :
    multiplier x i * loss (realize x) i =
      (2*v*u / (304192*4*(2-c)^2)) * (weight i * row i).f x := by
  rw [multiplier,Expr.f_mul]
  have hh : 0 < 2-c := sub_pos.mpr c_lt
  field_simp
  linarith only [congrArg (fun r => (weight i).f x*r) (row_eval x i ht hb)]

end
end Pessimal.Near.Basis7

