module

public import Heptagon.Exact

@[expose] public section

namespace Heptagon
noncomputable section
open Real

theorem t_seven : 7*t = π := by unfold t; ring

theorem sin_3t : sin (3*t) = v*(4*u^2-1) := by
  rw [sin_three_mul]
  change 3*v-4*v^3 = _
  linarith [congrArg (fun x : ℝ => v*x) v_sq]

theorem sin_5t : sin (5*t) = 2*v*u := by
  rw [show 5*t = π-2*t by linarith [t_seven],sin_pi_sub,sin_two_mul]
  rfl

theorem cos_5t : cos (5*t) = 1-2*u^2 := by
  rw [show 5*t = π-2*t by linarith [t_seven],cos_pi_sub,cos_two_mul]
  unfold u
  ring

theorem contact_left : cos (3*t)*X + sin (3*t)*Y = 2*u := by
  rw [cos_three_mul,sin_3t]
  unfold X Y
  rw [show cos t = u from rfl,show v*(4*u^2-1)*(v*(10*u^2-u-7/2)) =
    v^2*((4*u^2-1)*(10*u^2-u-7/2)) by ring,v_sq]
  linarith [congrArg (fun x : ℝ => (-5*u^3-5*u^2+19*u/4+7/2)*x) u_cubic]

theorem contact_right : cos (5*t)*(X-d) + sin (5*t)*Y = 2*u := by
  rw [cos_5t,sin_5t]
  unfold X Y d
  rw [show 2*v*u*(v*(10*u^2-u-7/2)) = v^2*(2*u*(10*u^2-u-7/2)) by ring,v_sq]
  linarith [congrArg (fun x : ℝ => (-5*u^2/2+u/2+7/4)*x) u_cubic]

theorem density_eq : 7*u*v/(2*critical) = density := by
  apply (div_eq_iff (by linarith [critical_bounds.1] : 2*critical ≠ 0)).mpr
  rw [critical_eq]
  unfold density
  linarith [congrArg (fun x : ℝ => v*(2109/194 - 1246*u/97)*x) u_cubic]

theorem critical_rough : 15326/10000 < critical ∧ critical < 15327/10000 := by
  constructor <;> linarith [critical_bounds.1,critical_bounds.2]

theorem d_bounds : 1900/1000 < d ∧ d < 1901/1000 := by
  unfold d
  constructor <;> linarith [u_bounds.1,u_bounds.2]

theorem sin3_bounds : 97/100 < sin (3*t) := by
  rw [sin_3t]
  have h : 224/100 < 4*u^2-1 := by linarith [u2_bounds.1]
  linarith [mul_le_mul v_bounds.1.le h.le (by norm_num) v_pos.le]

end
end Heptagon
