module

public import KernelH.Acute
public import KernelH.Patterns

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real

def Beam.pose (f : Beam) (x : ℝ) : Pose := ⟨f.g,f.z,x⟩

namespace Beam
variable {f : Beam} {a b n : ℝ}

private theorem incoming (h : f.Source a b) (hn : Same n (if f.g then b+π else a)) :
    Same (n+π) (b + if f.g then 0 else t*(1+f.z)) := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨l,hl⟩ := h.phase
  by_cases he : f.g = true
  · simp [he] at hk ⊢
    exact ⟨k+7,by push_cast; linarith [t_seven]⟩
  simp [he] at hk ⊢
  exact ⟨k-l+3,by push_cast; linarith [t_seven]⟩

private theorem outgoing (h : f.Source a b) (hn : Same n (if f.g then b+π else a)) :
    Same n (a - if f.g then t*(1+f.z) else 0) := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨l,hl⟩ := h.phase
  by_cases he : f.g = true
  · simp [he] at hk ⊢
    exact ⟨k+l+4,by push_cast; linarith [t_seven]⟩
  simp [he] at hk ⊢
  exact ⟨k,hk⟩

end Beam

namespace Tri
variable {r : Tri} {a b c x y z : ℝ} {i j k : ℤ}

/-- Angle at the common endpoint of the second and third edges.
    Its unit is radians. The variable x is the angle between the
    corresponding normal and reversed normal, in units of π/7. -/
def angle (r : Tri) (x : ℝ) := t*x+r.g.eps r.Y-r.h.eps r.Z

structure Turn (r : Tri) (x : ℝ) (i : ℤ) : Prop where
  joint : Joint (r.f.pose x) r.g.N r.h.N
  label : ∀ y z, Label (r.f.pose x) (r.g.pose y) (r.h.pose z) i
  limits : 2*t < r.angle x ∧ r.angle x < 276/100*t
  split : r.angle x/t = i+(r.g.z+r.h.z)/2+r.g.off r.Y-r.h.off r.Z

theorem label_formula {m n : ℝ} (h : r.Good a b c)
    (hm : Same m (if r.g.g then c+π else b)) (hn : Same n (if r.h.g then a+π else c))
    (he : t*x = m+π-n+k*(2*π)) :
    ∃ i : ℤ, x = i + (if r.g.g then 0 else r.g.z) + (if r.h.g then r.h.z else 0) ∧
      i%2 = (if r.g.g=r.h.g then 1 else 0) := by
  obtain ⟨l,hl⟩ := (Beam.incoming h.second hm).sub (Beam.outgoing h.third hn)
  have hs := congrArg (fun q : ℝ => (k:ℝ)*q) t_seven
  rcases Bool.eq_false_or_eq_true r.g.g with g|g <;>
    rcases Bool.eq_false_or_eq_true r.h.g with f|f <;> simp [g,f] at hl ⊢
  all_goals
    first
    | exact ⟨2*l+14*k,by apply mul_left_cancel₀ t_pos.ne'; push_cast; linarith,by omega⟩
    | exact ⟨1+2*l+14*k,by apply mul_left_cancel₀ t_pos.ne'; push_cast; linarith,by omega⟩
    | exact ⟨2+2*l+14*k,by apply mul_left_cancel₀ t_pos.ne'; push_cast; linarith,by omega⟩

private theorem make_turn {m n : ℝ} (h : r.Minimum a b c)
    (gN : r.g.N = dir m) (hN : r.h.N = dir n)
    (gm : Same m (if r.g.g then c+π else b)) (hn : Same n (if r.h.g then a+π else c)) :
    ∃ (x : ℝ) (i k : ℤ), r.Turn x i ∧ t*x = m+π-n+k*(2*π) := by
  obtain ⟨k,hk⟩ := reduce_angle (m+r.g.eps r.Y+π-(n+r.h.eps r.Z)) pi_pos
  let x := (m+π-n+k*(2*π))/t
  have he : t*x = m+π-n+k*(2*π) := mul_div_cancel₀ _ t_pos.ne'
  have ea : r.angle x = m+r.g.eps r.Y+π-(n+r.h.eps r.Z)+k*(2*π) := by
    unfold angle
    linarith
  have es : cross r.Y r.Z = mag r.Y*mag r.Z*sin (r.angle x) := by
    have hY := Beam.eps_lift h.second h.snd gN
    have hZ := Beam.eps_lift h.third h.trd hN
    calc
      _ = cross _ _ := congrArg₂ cross hY hZ
      _ = _ := by
        rw [smul_cross,cross_smul,cross_dir,ea,sin_add_int_mul_two_pi,
          show m+r.g.eps r.Y+π-(n+r.h.eps r.Z) = π-(n+r.h.eps r.Z-(m+r.g.eps r.Y))
            by ring,sin_pi_sub]
        ring
  have ec : dot r.Y r.Z = -(mag r.Y*mag r.Z*cos (r.angle x)) := by
    calc
      _ = dot _ _ := congrArg₂ dot (Beam.eps_lift h.second h.snd gN) (Beam.eps_lift h.third h.trd hN)
      _ = _ := by
        rw [smul_dot,dot_smul,dot_dir,ea,cos_add_int_mul_two_pi,
          show m+r.g.eps r.Y+π-(n+r.h.eps r.Z) = π-(n+r.h.eps r.Z-(m+r.g.eps r.Y))
            by ring,cos_pi_sub]
        ring
  rw [← ea,abs_le] at hk
  have hp := pos_of_mul_pos_right (es ▸ h.rot.pos : 0 < mag r.Y*mag r.Z*sin (r.angle x))
    (mul_nonneg (mag_nonneg _) (mag_nonneg _))
  have ha : 0 ≤ r.angle x := by
    by_contra! fail
    exact hp.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le fail.le hk.1)
  have bounds := h.angle_limits ⟨ha,hk.2⟩ ec
  obtain ⟨ig,ie⟩ := abs_le.mp (Beam.eps_bound h.second h.snd)
  obtain ⟨ih,iff⟩ := abs_le.mp (Beam.eps_bound h.third h.trd)
  have a0 : 0 < x := by
    apply pos_of_mul_pos_right _ t_pos.le
    have := bounds.1
    unfold angle at this
    linarith
  have a7 : x < 7 := by
    apply lt_of_mul_lt_mul_left _ t_pos.le
    have := bounds.2
    unfold angle at this
    linarith [t_pos]
  obtain ⟨i,form,par⟩ := label_formula h.toGood gm hn he
  have split : r.angle x/t = i+(r.g.z+r.h.z)/2+r.g.off r.Y-r.h.off r.Z := by
    unfold angle Beam.off
    rw [sub_div,add_div,mul_div_cancel_left₀ _ t_pos.ne']
    rcases Bool.eq_false_or_eq_true r.g.g with g|g <;>
      rcases Bool.eq_false_or_eq_true r.h.g with f|f <;>
      simp [sg,g,f] at form ⊢ <;> linarith
  refine ⟨x,i,k,⟨⟨a0,a7,?_,?_⟩,?_,bounds,split⟩,he⟩
  · rw [gN,hN,cross_dir,Beam.pose,he,sin_add_int_mul_two_pi,
      show m+π-n = π-(n-m) by ring,sin_pi_sub]
  · rw [gN,hN,dot_dir,Beam.pose,he,cos_add_int_mul_two_pi,
      show m+π-n = π-(n-m) by ring,cos_pi_sub,neg_neg]
  · intro y z
    have h0 := (lt_div_iff₀ t_pos).mpr bounds.1
    have h1 := (div_lt_iff₀ t_pos).mpr bounds.2
    have h2 := abs_le.mp (Beam.off_bound h.second h.snd)
    have h3 := abs_le.mp (Beam.off_bound h.third h.trd)
    refine ⟨h.first.z_unit,a0,form,par,?_,?_⟩
    · simp only [Beam.pose]; linarith
    · simp only [Beam.pose]; linarith

theorem Minimum.turns (h : r.Minimum a b c) :
    ∃ (x y z : ℝ) (i j k : ℤ), r.Turn x i ∧ r.rot.Turn y j ∧ r.rot.rot.Turn z k ∧
      Pattern (r.f.pose x) (r.g.pose y) (r.h.pose z) i j k := by
  obtain ⟨l,lN,lm⟩ := h.first.normal
  obtain ⟨m,mN,mm⟩ := h.second.normal
  obtain ⟨n,nN,nm⟩ := h.third.normal
  obtain ⟨x,i,u,hx,ex⟩ := make_turn h mN nN mm nm
  obtain ⟨y,j,v,hy,ey⟩ := make_turn h.rot nN lN nm lm
  obtain ⟨z,k,w,hz,ez⟩ := make_turn h.rot.rot lN mN lm mm
  refine ⟨x,y,z,i,j,k,hx,hy,hz,⟨hx.label y z,hy.label z x,hz.label x y,?_,?_⟩⟩
  · have h₁ := hx.limits
    have h₂ := hy.limits
    have h₃ := hz.limits
    simp only [angle,Tri.rot] at h₁ h₂ h₃
    have eq : t*(x+y+z) = 3*π + ((u+v+w:ℤ):ℝ)*(2*π) := by
      push_cast
      linarith
    have index : u+v+w = -1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have hneg : ((u+v+w:ℤ):ℝ) ≤ -2 := by exact_mod_cast (show u+v+w ≤ -2 by omega)
        linarith [mul_le_mul_of_nonneg_right hneg pi_pos.le,pi_pos,t_pos]
      · have hpos : 0 ≤ ((u+v+w:ℤ):ℝ) := by exact_mod_cast (show 0 ≤ u+v+w by omega)
        linarith [mul_nonneg hpos pi_pos.le,t_pos,t_seven]
    rw [index] at eq
    push_cast at eq
    change x+y+z=7
    apply mul_left_cancel₀ t_pos.ne'
    linarith [t_seven]
  · obtain ⟨i,hi⟩ := h.first.phase
    obtain ⟨j,hj⟩ := h.second.phase
    obtain ⟨k,hk⟩ := h.third.phase
    refine ⟨i+j+k,?_⟩
    simp only [Beam.pose]
    apply mul_left_cancel₀ t_pos.ne'
    push_cast
    linarith

theorem Turn.left (q : r.Turn x i) (h : r.Good a b c) : 0 < cross r.Y r.h.N := by
  have low := q.limits
  have bound := abs_le.mp (Beam.eps_bound h.third h.trd)
  unfold angle at low
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t*x+r.g.eps r.Y by linarith [t_pos])
    (by linarith [t_pos,t_seven])
  have he := cross_resolve r.g.N r.Y r.h.N h.second.unit
  obtain ⟨gy,gs⟩ := Beam.coords h.second h.snd
  unfold Beam.a at gy
  unfold Beam.y at gs
  rw [gy,gs,q.joint.sine,q.joint.cosine] at he
  simp only [Beam.pose] at he
  rw [he]
  have hp := mul_pos (Beam.mag_pos h.second h.snd) hs
  rw [sin_add] at hp
  linarith only [hp]

theorem Turn.right (q : r.Turn x i) (h : r.Good a b c) : 0 < cross r.g.N r.Z := by
  have low := q.limits
  have bound := abs_le.mp (Beam.eps_bound h.second h.snd)
  unfold angle at low
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t*x-r.h.eps r.Z by linarith [t_pos])
    (by linarith [t_pos,t_seven])
  have he := cross_resolve r.h.N r.g.N r.Z h.third.unit
  obtain ⟨gy,gs⟩ := Beam.coords h.third h.trd
  unfold Beam.a at gy
  unfold Beam.y at gs
  rw [gy,gs,cross_rev r.h.N r.g.N,dot_symm r.h.N r.g.N,q.joint.sine,q.joint.cosine] at he
  simp only [Beam.pose] at he
  rw [he]
  have hp := mul_pos (Beam.mag_pos h.third h.trd) hs
  rw [sin_sub] at hp
  linarith only [hp]

end Tri
end
end Heptagon.ShortEdge
