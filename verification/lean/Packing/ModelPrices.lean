module

public import Near.Reference
public import Near.Objective

@[expose] public section

/- Determinant prices at the regular heptagon. -/
namespace Pessimal.Near
noncomputable section
open Heptagon Real Set
open scoped ComplexConjugate

theorem scalar_rotate (i : Fin 7) (x y : ℂ) :
    scalar (m i*x) (m i*y) = scalar x y := by
  have he : scalar (m i*x) (m i*y) = Complex.normSq (m i) * scalar x y := by
    simp only [scalar,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring
  rw [he,Complex.normSq_eq_norm_sq,m_norm,one_pow,one_mul]

theorem rotate_side (i j : Fin 7) : side m (i+j) = m i * side m j := by
  rw [side,side,add_assoc,m_add i (j+1),m_add i j,mul_sub]

theorem tilt_m (i : Fin 7) : tilt m i = 1/2 := by
  have he : m i - ray m (i+3) (1/2) = m i * (1 + (u:ℂ)) := by
    rw [rotate_ray,opposite_midpoint,mul_neg,sub_neg_eq_add,mul_add,mul_one]
  rw [tilt,he,rotate_side,scalar_rotate]
  have hs : side m 3 = conj (m 3) - m 3 := by
    change m 4-m 3 = _; rw [m_four]
  simp [scalar,hs]

theorem w_m (i : Fin 7) : w m i = m i * Seven.half := by
  rw [w,tilt_m,trial_rotate]

private theorem den_m (i : Fin 7) :
    det (side m i) (side m (i+1)) = 2*v*u*(2-c) := by
  have he : side m i = m i * side m 0 := by simpa using rotate_side i 0
  rw [he,rotate_side,det_rotate]
  change det (m 1 - m 0) (m 2 - m 1) = _
  rw [m_zero,m_one,m_two]
  simp only [det,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,c]
  linarith only [congrArg (fun x => v*(u+1)*x) u_cubic]

theorem denT_m (i : Fin 7) : denT m i = 2*v*u*(2-c) := by
  rw [denT,show i+2 = i+1+1 by rw [add_assoc]; rfl,den_m]

theorem denB_m (i : Fin 7) : denB m i = 2*v*u*(2-c) := by
  rw [denB,show i+5 = i+4+1 by rw [add_assoc]; rfl,den_m]

private theorem dw (i j : Fin 7) :
    det (w m i) (side m (i+j)) = d/2*(m (j+1) - m j).im := by
  rw [w_m,rotate_side,det_rotate,det,Seven.half_re,Seven.half_im,zero_mul,sub_zero]
  rfl

private theorem dw1 (i : Fin 7) :
    det (w m i) (side m (i+1)) = d*v/2*(4*u^2-1-2*u) := by
  rw [dw,show (1+1:Fin 7)=2 by decide,m_one,m_two,Complex.sub_im]
  ring

private theorem dw2 (i : Fin 7) :
    det (w m i) (side m (i+2)) = d*v/2*(2-4*u^2) := by
  rw [dw,show (2+1:Fin 7)=3 by decide,m_two,m_three,Complex.sub_im]
  ring

private theorem dw4 (i : Fin 7) :
    det (w m i) (side m (i+4)) = det (w m i) (side m (i+2)) := by
  rw [dw,dw,show (4+1:Fin 7)=5 by decide,show (2+1:Fin 7)=3 by decide,m_five,m_four,
    Complex.sub_im,Complex.sub_im,Complex.conj_im,Complex.conj_im]
  ring

private theorem dw5 (i : Fin 7) :
    det (w m i) (side m (i+5)) = det (w m i) (side m (i+1)) := by
  rw [dw,dw,show (5+1:Fin 7)=6 by decide,show (1+1:Fin 7)=2 by decide,m_six,m_five,
    Complex.sub_im,Complex.sub_im,Complex.conj_im,Complex.conj_im]
  ring

theorem den_pos : 0 < 2*v*u*(2-c) :=
  mul_pos (mul_pos (mul_pos two_pos v_pos) u_pos)
    (by unfold c; linarith [u2_bounds.2])

theorem topA_m (i : Fin 7) : topA m i = 2*u^2-3/4 := by
  rw [topA,dw2,denT_m,div_eq_iff den_pos.ne']
  unfold c d
  linarith only [congrArg (fun x => v*(u+1)*(2*u-1)*x) u_cubic]

theorem topB_m (i : Fin 7) : topB m i = u^2-1/2 := by
  rw [topB,dw1,denT_m,div_eq_iff den_pos.ne']
  unfold c d
  linarith only [congrArg (fun x => v*(u+1)*(2*u-1)*x) u_cubic]

theorem lowA_m (i : Fin 7) : lowA m i = 2*u^2-3/4 := by
  rw [lowA,dw4,denB_m,← denT_m]
  exact topA_m i

theorem lowB_m (i : Fin 7) : lowB m i = u^2-1/2 := by
  rw [lowB,dw5,denB_m,← denT_m]
  exact topB_m i

theorem width_m (i : Fin 7) : width m i = 2*d*v := by
  rw [width,dw,show (3+1:Fin 7)=4 by decide,m_four,m_three,Complex.sub_im,Complex.conj_im]
  ring

theorem quad_m (i : Fin 7) : quad m i = 2*(2*u^2-3/4)*(d*v/2*(4*u^2-1-2*u)) := by
  rw [quad,dw5,dw1,topA_m,lowA_m]; ring

theorem linear_m (i : Fin 7) : linear m i = 4*v*u*(2*u^2-3/4+(u^2-1/2)) := by
  simp only [linear,base_m,topA_m,lowA_m,topB_m,lowB_m]; ring

theorem middle_m (i : Fin 7) : middle m i = 3*u^2-u/2-5/4 := by
  rw [middle,width_m,linear_m,quad_m,
    div_eq_iff (mul_pos (mul_pos two_pos d_pos) v_pos).ne']
  unfold d
  linarith only [congrArg (fun x => v*(2*u^2+2*u-1)*x) u_cubic]


theorem conditions (i : Fin 7) : Conditions m i := by
  have ha : 0 < 2*u^2-3/4 := by linarith [u2_bounds.1]
  have hb : 0 < u^2-1/2 := by linarith [u2_bounds.1]
  have hm : 0 < 3*u^2-u/2-5/4 := by linarith [u_bounds.2,u2_bounds.1]
  have hq : 0 < 4*u^2-1-2*u := by linarith [u_bounds.2,u2_bounds.1]
  have ha' : 4*density*(2*u^2-3/4) < 314/100 := by
    have he : 4*density*(2*u^2-3/4) = (24*u^2+272*u+38)/97 := by
      unfold density
      linarith only [congrArg (fun x => (178*u-157)*x) u_cubic]
    linarith [u_bounds.2,u2_bounds.2]
  have hb' : 4*density*(u^2-1/2) < 113/100 := by
    have he : 4*density*(u^2-1/2) = (368*u^2-356*u+130)/97 := by
      unfold density
      linarith only [congrArg (fun x => (178*u-157)*x) u_cubic]
    linarith [u_bounds.1,u2_bounds.2]
  have hm' : 4*density*(3*u^2-u/2-5/4) < 2626/1000 := by
    have he : 4*density*(3*u^2-u/2-5/4) = (-864*u^2+1072*u-10)/97 := by
      unfold density
      linarith only [congrArg (fun x => (267*u-280)*x) u_cubic]
    linarith [u_bounds.2,u2_bounds.1]
  constructor <;> simp only [denT_m,denB_m,width_m,quad_m,middle_m,topA_m,topB_m,lowA_m,lowB_m]
  · exact den_pos
  · exact den_pos
  · exact mul_pos (mul_pos two_pos d_pos) v_pos
  · exact mul_pos (mul_pos two_pos ha) (mul_pos (half_pos (mul_pos d_pos v_pos)) hq)
  · exact ha
  · exact hb
  · exact ha
  · exact hb
  · exact hm
  · exact ha'
  · exact hb'
  · exact ha'
  · exact hb'
  · exact hm'

end
end Pessimal.Near

