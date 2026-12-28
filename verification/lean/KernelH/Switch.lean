module

public import KernelH.Active

@[expose] public section

namespace Heptagon.ShortEdge.Beam
noncomputable section
open Real

/-- A permissible change at a tie. All scalar quantities used by the
    minimization argument, including the projection gap, stay fixed. -/
structure Replacement (f g : Beam) (A B : ℝ) (E : Vec) : Prop where
  source : g.Source A B
  fits : g.Fits E
  phase : g.z = f.z
  normal : g.a E = f.a E
  paid : g.credit E = f.credit E

/-- The velocity enters the closed angular sector at both endpoints. -/
structure Enter (f : Beam) (E V : Vec) : Prop where
  lower : f.left E = 0 → 0 ≤ f.left V
  upper : f.right E = 0 → f.right V ≤ 0

variable {f g : Beam} {A B : ℝ} {E V : Vec}

private theorem left_eq (h : f.Source A B) (e : f.Fits E) (ht : f.left E = 0) :
    f.eps E = lo f.g f.z := by
  obtain ⟨hl,hu⟩ := offset h e
  apply hl.eq_or_lt.elim Eq.symm
  intro lt
  rw [left,blade_eq h e] at ht
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt)
    (by linarith [t_seven,t_pos,width f.g f.z])
  exact ((mul_pos (mag_pos h e) hs).ne' ht).elim

private theorem right_eq (h : f.Source A B) (e : f.Fits E) (ht : f.right E = 0) :
    f.eps E = hi f.g f.z := by
  obtain ⟨hl,hu⟩ := offset h e
  apply hu.eq_or_lt.elim id
  intro lt
  rw [right,blade_eq h e] at ht
  have hs := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr lt)
    (by linarith [t_seven,t_pos,width f.g f.z])
  exact ((mul_neg_of_pos_of_neg (mag_pos h e) hs).ne ht).elim

private theorem switch (h : f.Source A B) (e : f.Fits E)
    (ht : f.eps E = lo f.g f.z ∨ f.eps E = hi f.g f.z) :
    ∃ g, Replacement f g A B E ∧ g.left E = -f.right E ∧ g.right E = -f.left E := by
  obtain ⟨n,hN,k,hk⟩ := h.normal
  let g : Beam := ⟨!f.g,f.z,dir (n+2*f.eps E)⟩
  have src : g.Source A B := by
    refine ⟨h.z_unit,h.phase,n+2*f.eps E,rfl,?_⟩
    obtain ⟨l,hl⟩ := h.phase
    cases ex : f.g <;> rcases ht with ht|ht <;> simp [g,ex,lo,hi,sg] at ht hk ⊢
    · exact ⟨k-l-4, by push_cast; linarith [t_seven]⟩
    · exact ⟨k-l-3, by push_cast; linarith [t_seven]⟩
    · exact ⟨k+l+3, by push_cast; linarith [t_seven]⟩
    · exact ⟨k+l+4, by push_cast; linarith [t_seven]⟩
  have ha : g.a E = f.a E := by
    rw [(coords h e).1,a]
    calc
      _ = dot g.N _ := congrArg (dot g.N) (eps_lift h e hN)
      _ = _ := by
        simp only [g,dot_smul,dot_dir,show n+f.eps E-(n+2*f.eps E) = -f.eps E by ring,cos_neg]
  have hy : g.y E = -f.y E := by
    rw [(coords h e).2,y]
    calc
      _ = cross g.N _ := congrArg (cross g.N) (eps_lift h e hN)
      _ = _ := by
        simp [g,cross_dir,show n+f.eps E-(n+2*f.eps E) = -f.eps E by ring]
  have h₁ : lo g.g g.z = -hi f.g f.z := by simp [g,lo,hi,sg_not]; ring
  have h₂ : hi g.g g.z = -lo f.g f.z := by simp [g,lo,hi,sg_not]; ring
  have gl : g.left E = -f.right E := by
    rw [left,right,h₁,blade,blade,hy,ha,sin_neg,cos_neg]; ring
  have gr : g.right E = -f.left E := by
    rw [left,right,h₂,blade,blade,hy,ha,sin_neg,cos_neg]; ring
  have fit : g.Fits E :=
    ⟨ha.symm ▸ e.normal,by linarith [e.upper],by linarith [e.lower],e.short⟩
  refine ⟨g,⟨src,fit,rfl,ha,?_⟩,gl,gr⟩
  rw [credit,hy]
  exact short_flip f.g f.z _

private theorem replace_left (h : f.Source A B) (e : f.Fits E) :
    ∃ g, Replacement f g A B E ∧ 0 < g.left E := by
  rcases e.lower.eq_or_lt with ht|ht
  · have he := left_eq h e ht.symm
    obtain ⟨g,hg,gl,_⟩ := switch h e (.inl he)
    refine ⟨g,hg,?_⟩
    rw [gl,neg_pos]
    apply e.upper.lt_of_ne
    intro hr
    linarith [right_eq h e hr,width f.g f.z,t_pos]
  exact ⟨f,⟨h,e,rfl,rfl,rfl⟩,ht⟩

private theorem replace_right (h : f.Source A B) (e : f.Fits E) :
    ∃ g, Replacement f g A B E ∧ g.right E < 0 := by
  rcases e.upper.eq_or_lt with ht|ht
  · have he := right_eq h e ht
    obtain ⟨g,hg,_,gr⟩ := switch h e (.inr he)
    refine ⟨g,hg,?_⟩
    rw [gr,neg_neg_iff_pos]
    apply e.lower.lt_of_ne
    intro hl
    linarith [left_eq h e hl.symm,width f.g f.z,t_pos]
  exact ⟨f,⟨h,e,rfl,rfl,rfl⟩,ht⟩

private theorem blade_cross (h : f.Source A B) (e : f.Fits E) (V : Vec) :
    cross E V = mag E * f.blade (f.eps E) V := by
  obtain ⟨a,y⟩ := coords h e
  change dot f.N E = _ at a
  change cross f.N E = _ at y
  rw [cross_resolve f.N E V h.unit,a,y,blade,Beam.y,Beam.a]
  ring

theorem choose_enter (h : f.Source A B) (e : f.Fits E) (V : Vec) :
    ∃ g, Replacement f g A B E ∧ g.Enter E V := by
  rcases le_total 0 (cross E V) with hp|hp
  · obtain ⟨g,hg,hr⟩ := replace_right h e
    refine ⟨g,hg,⟨?_,fun ht => (hr.ne ht).elim⟩⟩
    intro hl
    rw [blade_cross hg.source hg.fits,left_eq hg.source hg.fits hl] at hp
    exact nonneg_of_mul_nonneg_right hp (mag_pos hg.source hg.fits)
  · obtain ⟨g,hg,hl⟩ := replace_left h e
    refine ⟨g,hg,⟨fun ht => (hl.ne' ht).elim,?_⟩⟩
    intro hr
    rw [blade_cross hg.source hg.fits,right_eq hg.source hg.fits hr] at hp
    exact nonpos_of_mul_nonpos_right hp (mag_pos hg.source hg.fits)

theorem choose_negative (h : f.Source A B) (e : f.Fits E) :
    ∃ g, Replacement f g A B E ∧ g.Enter E (-perp g.N) := by
  obtain ⟨g,hg,hl⟩ := replace_left h e
  refine ⟨g,hg,⟨fun ht => (hl.ne' ht).elim,fun _ => ?_⟩⟩
  obtain ⟨_,_,ha,hb⟩ := cone_size g.g hg.source.z_unit
  have hc := cos_pos_of_mem_Ioo (show hi g.g g.z ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [t_seven,t_pos]⟩)
  simp [right,blade,y,a,hg.source.unit,hc.le]

theorem choose_positive (h : f.Source A B) (e : f.Fits E) :
    ∃ g, Replacement f g A B E ∧ g.Enter E (perp g.N) := by
  obtain ⟨g,hg,hr⟩ := replace_right h e
  refine ⟨g,hg,⟨fun _ => ?_,fun ht => (hr.ne ht).elim⟩⟩
  obtain ⟨ha,hb,_⟩ := cone_size g.g hg.source.z_unit
  have hc := cos_pos_of_mem_Ioo (show lo g.g g.z ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [t_seven,t_pos],by linarith [pi_pos]⟩)
  simp [left,blade,y,a,hg.source.unit,hc.le]

end
end Heptagon.ShortEdge.Beam
