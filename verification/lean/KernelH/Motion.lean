module

public import KernelH.Margin
public import KernelH.Velocity

@[expose] public section

/- A minimizing triangle cannot have a projection gap. Rotate the
   other two edge vectors tangentially to their supporting lines, then
   restore closure by moving the edge with the gap. This is an affine
   motion in edge space and only the one-sided slope estimates matter. -/
namespace Heptagon.ShortEdge.Tri
noncomputable section
open Real Filter Topology

variable {r : Tri} {a b c k l n : ℝ}

private def V (r : Tri) := perp r.g.N-perp r.h.N
private def W (r : Tri) := -perp r.g.N
private def U (r : Tri) := perp r.h.N
private def move (r : Tri) (s : ℝ) : Tri :=
  ⟨r.f,r.g,r.h,r.X+s • V r,r.Y+s • W r,r.Z+s • U r⟩

private theorem inward (h : r.Minimum a b c) : dot r.X (V r) < 0 := by
  obtain ⟨_,_,_,_,_,_,_,hy,hz,_⟩ := h.turns
  have hg : 0 < cross r.X r.g.N := hz.left h.rot.rot.toGood
  have hh : 0 < cross r.h.N r.X := hy.right h.rot.toGood
  simp only [V,dot_sub,dot_perp]
  linarith [cross_rev r.X r.h.N]

private theorem feasible (h : r.Minimum a b c)
    (hg : height r.f.z < r.f.a r.X) (hy : mag r.Y < cut) (hz : mag r.Z < cut)
    (ef : r.f.Enter r.X (V r)) (eg : r.g.Enter r.Y (W r)) (eh : r.h.Enter r.Z (U r)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (move r s).Good a b c := by
  have f₀ := ef.stay h.fst (.inl hg) (.inr (inward h))
  have f₁ := eg.stay h.snd (.inr (by simp [W,Beam.a])) (.inl hy)
  have f₂ := eh.stay h.trd (.inr (by simp [U,Beam.a])) (.inl hz)
  have pos := strict_event (f:=fun _ => 0) (g:=fun s => cross (r.X+s • V r) (r.Y+s • W r))
    (by fun_prop) (by unfold cross; fun_prop) (by simpa using h.pos)
  filter_upwards [f₀,f₁,f₂,pos] with s hs ht hu hp
  refine ⟨h.first,h.second,h.third,hs,ht,hu,?_,hp.le⟩
  simp only [move,V,W,U,smul_sub,smul_neg]
  rw [← h.closed]
  abel

private theorem differential (h : r.Good a b c) (s k l n : ℝ) :
    cross (r.X+s • V r) (r.Y+s • W r)/2 +
      (r.f.credit r.X+s*k*r.f.y (V r)) +
      (r.g.credit r.Y+s*l*r.g.y (W r)) +
      (r.h.credit r.Z+s*n*r.h.y (U r)) =
    r.score + s*(s*cross (V r) (W r)/2-r.descent k l n) := by
  have e := congrArg (dot r.h.N) h.closed
  simp only [dot_add,dot_zero] at e
  simp only [score,descent,V,W,U,Beam.a,Beam.y,cross_add,add_cross,cross_smul,smul_cross,
    cross_sub,sub_cross,cross_neg,smul_dot,cross_perp,perp_cross,perp_dot,
    h.second.unit,h.third.unit,cross_self,add_dot,sub_dot,dot_symm r.X r.g.N,
    dot_symm r.f.N r.h.N,dot_symm r.f.N r.g.N]
  linarith only [congrArg (fun x => s*x) e]

private theorem improve (h : r.Minimum a b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (move r s).score < r.score := by
  obtain ⟨k,hk,f⟩ := Beam.variation h.first r.X (V r)
  obtain ⟨l,hl,g⟩ := Beam.variation h.second r.Y (W r)
  obtain ⟨n,hn,u⟩ := Beam.variation h.third r.Z (U r)
  obtain ⟨_,_,_,_,_,_,q,_⟩ := h.turns
  have hd := positive_descent h.toGood q hk hl hn
  have δ := strict_event (f:=fun s => s*cross (V r) (W r)/2) (g:=fun _ => r.descent k l n)
    (by fun_prop) (by fun_prop) (by simpa using hd)
  filter_upwards [f,g,u,δ,small_positive] with s hf hg hu hδ hs
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add (le_refl _) hf) hg) hu
    _ = _ := differential h.toGood s k l n
    _ < _ := add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs (sub_neg.mpr hδ))

private theorem no_gap (h : r.Minimum a b c) (hy : mag r.Y < cut) (hz : mag r.Z < cut) :
    r.f.a r.X = height r.f.z := by
  apply le_antisymm _ h.fst.normal
  by_contra! gap
  obtain ⟨g,hg,eg⟩ := Beam.choose_negative h.second h.snd
  obtain ⟨u,hu,eu⟩ := Beam.choose_positive h.third h.trd
  obtain ⟨f,hf,ef⟩ := Beam.choose_enter h.first h.fst (perp g.N-perp u.N)
  let s : Tri := ⟨f,g,u,r.X,r.Y,r.Z⟩
  have same : s.score = r.score := by simp only [s,score,hf.paid,hg.paid,hu.paid]
  have hs : s.Minimum a b c := by
    refine ⟨⟨hf.source,hg.source,hu.source,hf.fits,hg.fits,hu.fits,h.closed,h.direct⟩,
      same.trans_le h.low,?_⟩
    intro v hv e₁ e₂ e₃
    exact same.trans_le (h.opt v hv (e₁.trans hf.phase) (e₂.trans hg.phase) (e₃.trans hu.phase))
  have gs : height s.f.z < s.f.a s.X := by
    change height f.z < f.a r.X
    rw [hf.normal,hf.phase]
    exact gap
  obtain ⟨d,good,less⟩ := ((feasible hs gs hy hz ef eg eu).and (improve hs)).exists
  exact less.not_ge (hs.opt _ good rfl rfl rfl)

theorem Minimum.interior (h : r.Minimum a b c) : mag r.X < cut := by
  by_contra! bad
  have big : ¬mag r.X < large := by unfold cut at bad; unfold large; linarith
  have yl : mag r.Y < large := Or.resolve_left h.rot.rot.excludes big
  have zl : mag r.Z < large := Or.resolve_right h.rot.excludes big
  have lc : large < cut := by norm_num [large,cut]
  have eq := no_gap h (yl.trans lc) (zl.trans lc)
  have ht := Beam.touch_small h.first h.fst eq
  unfold cut at bad
  linarith

theorem Minimum.contact (h : r.Minimum a b c) : r.f.a r.X = height r.f.z :=
  no_gap h h.rot.interior h.rot.rot.interior

end
end Heptagon.ShortEdge.Tri
