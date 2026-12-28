module

public import KernelH.Beam

@[expose] public section

/- We minimize with the orientations fixed. A finite union over the
   choices of normals avoids any assumption about differentiability or
   continuity of a rule for choosing the nearest one. -/
namespace Heptagon.ShortEdge
noncomputable section
open Set

structure Tri where
  f : Beam
  g : Beam
  h : Beam
  X : Vec
  Y : Vec
  Z : Vec

namespace Tri
def score (r : Tri) := cross r.X r.Y/2 + r.f.credit r.X + r.g.credit r.Y + r.h.credit r.Z
def rot (r : Tri) : Tri := ⟨r.g,r.h,r.f,r.Y,r.Z,r.X⟩
theorem rot_three (r : Tri) : r.rot.rot.rot = r := rfl

structure Good (r : Tri) (a b c : ℝ) : Prop where
  first : r.f.Source a b
  second : r.g.Source b c
  third : r.h.Source c a
  fst : r.f.Fits r.X
  snd : r.g.Fits r.Y
  trd : r.h.Fits r.Z
  closed : r.X+r.Y+r.Z = 0
  direct : 0 ≤ cross r.X r.Y

structure Minimum (r : Tri) (a b c : ℝ) : Prop extends r.Good a b c where
  low : r.score ≤ critical
  opt : ∀ s : Tri, s.Good a b c → s.f.z=r.f.z → s.g.z=r.g.z → s.h.z=r.h.z → r.score ≤ s.score

variable {r s : Tri} {a b c : ℝ}

theorem Good.rot (h : r.Good a b c) : r.rot.Good b c a := by
  exact ⟨h.second,h.third,h.first,h.snd,h.trd,h.fst,cyclic _ _ _ h.closed,
    h.direct.trans_eq (cyclic_cross _ _ _ h.closed).symm⟩

theorem Good.score_rot (h : r.Good a b c) : r.rot.score = r.score := by
  simp only [Tri.rot,score,cyclic_cross _ _ _ h.closed]
  ring

theorem Minimum.rot (h : r.Minimum a b c) : r.rot.Minimum b c a := by
  refine ⟨h.toGood.rot,h.score_rot.trans_le h.low,?_⟩
  intro s hs h₁ h₂ h₃
  rw [h.score_rot,← hs.score_rot,← hs.rot.score_rot]
  exact h.opt _ hs.rot.rot h₃ h₁ h₂

private abbrev Edges := Vec × Vec × Vec
private def region (f g h : Beam) : Set Edges :=
  {p | f.Fits p.1 ∧ g.Fits p.2.1 ∧ h.Fits p.2.2 ∧
    p.1+p.2.1+p.2.2=0 ∧ 0 ≤ cross p.1 p.2.1}

private def value (f g h : Beam) (p : Edges) := score ⟨f,g,h,p.1,p.2.1,p.2.2⟩

private theorem closed_fits (f : Beam) : IsClosed {E | f.Fits E} := by
  have he : {E | f.Fits E} =
      {E | height f.z ≤ f.a E ∧ 0 ≤ f.left E ∧ f.right E ≤ 0 ∧ dot E E ≤ cut^2} := by
    ext E
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.normal,h.lower,h.upper,h.short⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
  rw [he]
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))
  all_goals
    simp only [Beam.left,Beam.right,Beam.blade,Beam.y,Beam.a,dot,cross]
    exact isClosed_le (by fun_prop) (by fun_prop)

private theorem region_closed (f g h : Beam) : IsClosed (region f g h) := by
  unfold region
  refine IsClosed.and ((closed_fits f).preimage continuous_fst)
    (IsClosed.and ((closed_fits g).preimage (continuous_fst.comp continuous_snd))
      (IsClosed.and ((closed_fits h).preimage (continuous_snd.comp continuous_snd))
      (IsClosed.and ?_ ?_)))
  · exact isClosed_eq (by fun_prop) continuous_const
  · unfold cross
    exact isClosed_le continuous_const (by fun_prop)

private theorem fits_bound {f : Beam} {E : Vec} (h : f.Fits E) :
    (-cut,-cut) ≤ E ∧ E ≤ (cut,cut) := by
  have he := h.short
  rw [square_eq] at he
  have hp : 0 ≤ cut := by norm_num [cut]
  have h₁ := abs_le.mp (abs_le_of_sq_le_sq
    (by linarith [sq_nonneg E.2] : E.1^2 ≤ cut^2) hp)
  have h₂ := abs_le.mp (abs_le_of_sq_le_sq
    (by linarith [sq_nonneg E.1] : E.2^2 ≤ cut^2) hp)
  exact ⟨⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩⟩

private theorem region_compact (f g h : Beam) : IsCompact (region f g h) := by
  let low : Vec := (-cut,-cut)
  let high : Vec := (cut,cut)
  apply (isCompact_Icc (a:=((low,low,low):Edges)) (b:=((high,high,high):Edges))).of_isClosed_subset
    (region_closed _ _ _)
  rintro p ⟨h₁,h₂,h₃,_⟩
  obtain ⟨a,d⟩ := fits_bound h₁
  obtain ⟨b,e⟩ := fits_bound h₂
  obtain ⟨c,f⟩ := fits_bound h₃
  exact ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩

private theorem value_cont (f g h : Beam) : Continuous (value f g h) := by
  unfold value score Beam.credit short clip τ Beam.y cross
  dsimp only
  have hv := v_pos.ne'
  fun_prop

private def scores (a b c x y z : ℝ) : Set ℝ :=
  ⋃ f ∈ {f : Beam | f.Source a b ∧ f.z = x},
  ⋃ g ∈ {g : Beam | g.Source b c ∧ g.z = y},
  ⋃ h ∈ {h : Beam | h.Source c a ∧ h.z = z}, value f g h '' region f g h

private theorem compact (a b c x y z : ℝ) : IsCompact (scores a b c x y z) :=
  (Beam.source_finite a b x).isCompact_biUnion fun f _ =>
  (Beam.source_finite b c y).isCompact_biUnion fun g _ =>
  (Beam.source_finite c a z).isCompact_biUnion fun h _ =>
  (region_compact f g h).image (value_cont f g h)

private theorem mem_scores {x y z q : ℝ} : q ∈ scores a b c x y z ↔
    ∃ r : Tri, r.Good a b c ∧ r.f.z=x ∧ r.g.z=y ∧ r.h.z=z ∧ r.score=q := by
  simp only [scores,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_image]
  constructor
  · rintro ⟨f,⟨fa,fs⟩,g,⟨gb,gs⟩,h,⟨hc,hs⟩,p,⟨pf,pg,ph,cl,dir⟩,he⟩
    exact ⟨⟨f,g,h,p.1,p.2.1,p.2.2⟩,⟨fa,gb,hc,pf,pg,ph,cl,dir⟩,fs,gs,hs,he⟩
  rintro ⟨r,G,fs,gs,hs,he⟩
  exact ⟨r.f,⟨G.first,fs⟩,r.g,⟨G.second,gs⟩,r.h,⟨G.third,hs⟩,(r.X,r.Y,r.Z),
    ⟨G.fst,G.snd,G.trd,G.closed,G.direct⟩,he⟩

theorem Good.minimize (h : r.Good a b c) (hl : r.score ≤ critical) :
    ∃ s : Tri, s.Minimum a b c ∧ s.score ≤ r.score := by
  have hr : r.score ∈ scores a b c r.f.z r.g.z r.h.z :=
    mem_scores.mpr ⟨r,h,rfl,rfl,rfl,rfl⟩
  obtain ⟨q,hq,hmin⟩ := (compact _ _ _ _ _ _).exists_isMinOn ⟨_,hr⟩
    (continuous_id.continuousOn)
  obtain ⟨s,hs,h₁,h₂,h₃,he⟩ := mem_scores.mp hq
  have le : s.score ≤ r.score := he.trans_le (hmin hr)
  refine ⟨s,⟨hs,le.trans hl,?_⟩,le⟩
  intro u hu ea eb ec
  exact he.trans_le (hmin (mem_scores.mpr
    ⟨u,hu,ea.trans h₁,eb.trans h₂,ec.trans h₃,rfl⟩))

end Tri
end
end Heptagon.ShortEdge
