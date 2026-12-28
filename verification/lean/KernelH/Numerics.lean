module

public import KernelH.Pack
public import Mathlib.Tactic.IntervalCases
public import Heptagon.Phases
public import Heptagon.Envelope

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real

def C := (X - d*cos (3*t))/2
def η := 1-u
def β := t*v

/-- The tangent and cotangent of half the angle whose measure in units
    of π/7 is x. We only use the cotangent when the angle is positive. -/
def T (x : ℝ) := tan (t*x/2)
def L (x : ℝ) := T (7-x)
def slope (y : ℝ) := t*(1+y^2)/2

theorem C_eq : C = -4*u^2+2*u+7/4 := by
  have hu : cos (3*t) = 2*u^2-u-1/2 := by
    rw [cos_three_mul]
    change 4*u^3-3*u = _
    linarith [u_cubic]
  rw [C,hu]
  unfold X d
  linarith [u_cubic]

theorem C_bounds : 3049/10000 < C ∧ C < 305/1000 := by
  rw [C_eq]
  constructor <;> linarith [u_bounds.1,u_bounds.2,u2_bounds.1,u2_bounds.2]

theorem C_pos : 0 < C := by linarith [C_bounds.1]
theorem β_bounds : 194/1000 < β ∧ β < 195/1000 := by
  have hl := mul_le_mul t_bounds.1.le v_bounds.1.le (by norm_num) t_pos.le
  have hu := mul_le_mul t_bounds.2.le v_bounds.2.le v_pos.le (by norm_num)
  unfold β
  constructor <;> linarith
theorem η_bounds : 99/1000 < η ∧ η < 1/10 := by
  unfold η
  constructor <;> linarith [u_bounds.1,u_bounds.2]

theorem angle_pos {x : ℝ} (hx : 0 < x) : 0 < t*x := mul_pos t_pos hx
theorem angle_lt {x : ℝ} (hx : x < 7) : t*x < π := by
  linarith [mul_lt_mul_of_pos_left hx t_pos,t_seven]

theorem sin_angle {x : ℝ} (hx : 0 < x) (hu : x < 7) : 0 < sin (t*x) :=
  sin_pos_of_pos_of_lt_pi (angle_pos hx) (angle_lt hu)

theorem T_pos {x : ℝ} (hx : 0 < x) (hu : x < 7) : 0 < T x :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [angle_pos hx]) (by linarith [angle_lt hu])

theorem L_pos {x : ℝ} (hx : 0 < x) (hu : x < 7) : 0 < L x :=
  T_pos (by linarith) (by linarith)

theorem L_eq (x : ℝ) : L x = (T x)⁻¹ := by
  rw [L,T,T,show t*(7-x)/2 = π/2-t*x/2 by linarith [t_seven],tan_pi_div_two_sub]

theorem L_upper {x : ℝ} (hx : 0 < x) (hu : x < 7) : L x ≤ 2/(t*x) := by
  have ht := lt_tan (show 0 < t*x/2 by linarith [angle_pos hx])
    (by linarith [angle_lt hu])
  rw [L_eq,← inv_div]
  simpa [one_div,T] using one_div_le_one_div_of_le (by linarith [angle_pos hx]) ht.le

theorem T_sin {x : ℝ} (hx : 0 < x) (hu : x < 7) :
    T x * sin (t*x) = 1-cos (t*x) := by
  let y := t*x/2
  have cn : 0 < cos y := cos_pos_of_mem_Ioo
    ⟨by unfold y; linarith [angle_pos hx,pi_pos],by unfold y; linarith [angle_lt hu]⟩
  have eq : t*x = 2*y := by unfold y; ring
  change tan y * sin (t*x) = _
  rw [eq,tan_eq_sin_div_cos,sin_two_mul,cos_two_mul]
  calc
    _ = 2*sin y^2 := by field_simp
    _ = _ := by linarith [sin_sq_add_cos_sq y]

theorem L_sin {x : ℝ} (hx : 0 < x) (hu : x < 7) :
    L x * sin (t*x) = 1+cos (t*x) := by
  have ht := T_sin (x:=7-x) (by linarith) (by linarith)
  rw [show t*(7-x)=π-t*x by linarith [t_seven],sin_pi_sub,cos_pi_sub,sub_neg_eq_add] at ht
  exact ht

theorem T_two : T 2 = v/u := by
  rw [T,show t*2/2=t by ring,tan_eq_sin_div_cos]
  rfl

theorem L_two : L 2 = u/v := by rw [L_eq,T_two,inv_div]
theorem T_three : T 3 * sin (3*t) = 1-cos (3*t) := by
  rw [mul_comm 3 t]
  exact T_sin (by norm_num) (by norm_num)
theorem L_three : L 3 * sin (3*t) = 1+cos (3*t) := by
  rw [mul_comm 3 t]
  exact L_sin (by norm_num) (by norm_num)

theorem cos3_interval :
    222520933955/10^12 ≤ cos (3*t) ∧ cos (3*t) ≤ 222520933958/10^12 := by
  rw [cos_three_mul]
  rw [show cos t = u from rfl]
  constructor <;> linarith [u_cubic,u2_bounds.1,u2_bounds.2,u_bounds.1,u_bounds.2]

theorem sin3_interval :
    974927912180/10^12 ≤ sin (3*t) ∧ sin (3*t) ≤ 974927912184/10^12 := by
  rw [sin_3t]
  have hl := mul_le_mul v_bounds.1.le
    (show 4*(9009688679024/10000000000000)^2-1 ≤ 4*u^2-1 by linarith [u2_bounds.1])
    (by norm_num) v_pos.le
  have hu := mul_le_mul v_bounds.2.le
    (show 4*u^2-1 ≤ 4*(9009688679025/10000000000000)^2-1 by linarith [u2_bounds.2])
    (by linarith [u2_bounds.1]) (by norm_num)
  constructor <;> linarith

open Coeff

/-- A rounded atom records its own proof of the enclosure, so the
    coefficient test has no assumed numerical constants. -/
def rounded (x : ℝ) (n : ℕ) : Prop := |x*10^11 - (n:ℝ)| ≤ 1

theorem rounded_mul {x a b : ℝ} {n : ℕ} (ha : 0 < a) (hx : x*a = b)
    (hl : ((n:ℝ)-1)*a ≤ b*10^11) (hu : b*10^11 ≤ ((n:ℝ)+1)*a) :
    rounded x n := by
  rw [rounded,abs_le]
  rw [← hx] at hl hu
  constructor <;> apply le_of_mul_le_mul_right _ ha <;> linarith

def numT : ℕ → ℕ
  | 1 => 22824347439
  | 2 => 48157461881
  | 3 => 79747338888
  | 4 => 125396033766
  | 5 => 207652139657
  | 6 => 438128626754
  | _ => 0

theorem rounded_T (n : ℕ) (hn : n ≤ 6) : rounded (T n) (numT n) := by
  have h1 : T 1 * v = 1-u := by
    simpa [u,v] using T_sin (x:=1) (by norm_num) (by norm_num)
  have h6 : T 6 * v = 1+u := by
    simpa [L,show (7:ℝ)-1=6 by norm_num,u,v] using L_sin (x:=1) (by norm_num) (by norm_num)
  have h5 : T 5 = u/v := by simpa [L,show (7:ℝ)-2=5 by norm_num] using L_two
  have hs : 0 < sin (3*t) := by linarith [sin3_bounds]
  interval_cases n
  · norm_num [T,numT,rounded]
  · norm_num [numT]
    apply rounded_mul v_pos h1 <;> norm_num <;> linarith [v_bounds.1,v_bounds.2,u_bounds.1,u_bounds.2]
  · norm_num [numT,T_two]
    apply rounded_mul u_pos (div_mul_cancel₀ v u_pos.ne') <;> norm_num <;>
      linarith [v_bounds.1,v_bounds.2,u_bounds.1,u_bounds.2]
  · norm_num [numT]
    apply rounded_mul hs T_three <;> norm_num <;>
      linarith [cos3_interval.1,cos3_interval.2,sin3_interval.1,sin3_interval.2]
  · norm_num [numT]
    rw [show T 4 = L 3 by rw [L]; norm_num]
    apply rounded_mul hs L_three <;> norm_num <;>
      linarith [cos3_interval.1,cos3_interval.2,sin3_interval.1,sin3_interval.2]
  · norm_num [numT,h5]
    apply rounded_mul v_pos (div_mul_cancel₀ u v_pos.ne') <;> norm_num <;>
      linarith [v_bounds.1,v_bounds.2,u_bounds.1,u_bounds.2]
  · norm_num [numT]
    apply rounded_mul v_pos h6 <;> norm_num <;> linarith [v_bounds.1,v_bounds.2,u_bounds.1,u_bounds.2]

def unitAtom (x : ℝ) (n : ℕ) (h : rounded x n) : Expr 0 :=
  .atom ⟨n,0,1,1,x,by norm_num [Coeff.scale,rounded] at h ⊢; exact h⟩

def atanN (n : ℕ) := unitAtom (T (min n 6 : ℕ)) (numT (min n 6)) (rounded_T _ (min_le_right _ _))
def atC := unitAtom C 30495813209 (by
  rw [rounded,abs_le,C_eq]
  constructor <;> linarith [u_bounds.1,u_bounds.2,u2_bounds.1,u2_bounds.2])
def atU := unitAtom u 90096886790 (by
  rw [rounded,abs_le]
  norm_num
  constructor <;> linarith [u_bounds.1,u_bounds.2])
def atV := unitAtom v 43388373912 (by
  rw [rounded,abs_le]
  norm_num
  constructor <;> linarith [v_bounds.1,v_bounds.2])
def atA := unitAtom critical 153267544468 (by
  rw [rounded,abs_le]
  norm_num
  constructor <;> linarith [critical_bounds.1,critical_bounds.2])
def atT := unitAtom t 44879895051 (by
  rw [rounded,abs_le,t]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20])
def atTwoDiv := unitAtom (2/t) 445633840657 (by
  apply rounded_mul t_pos (div_mul_cancel₀ _ t_pos.ne') <;> norm_num <;>
    unfold t <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20])

end
end Heptagon.ShortEdge
