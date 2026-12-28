module

public import Heptagon.ShortTriples
public import Three

@[expose] public section

/- The closed short-side optimization in the motion lemma. The
   contact implication uses the feasible model and the actual
   variation lemma. It does not need the subsequent sharp lower
   bound for triples with three contacts. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Set

/-- The model is a valid competitor, with the short transfer on
    every side. Its three transfers vanish individually. -/
theorem short_model :
    let A := H
    let B := translate horizontal H
    let C := Pessimal.turn offset H
    ShortTriple A B C ∧ shortTransfer A B = 0 ∧ shortTransfer B C = 0 ∧
      shortTransfer C A = 0 ∧ shortObjective A B C = critical := by
  let A := H
  let B := translate horizontal H
  let C := Pessimal.turn offset H
  have ha : UnitCopy A := ⟨IsometryEquiv.refl ℂ,by change id '' H = H; simp⟩
  have hb : UnitCopy B := ⟨IsometryEquiv.addLeft horizontal,rfl⟩
  have hc : UnitCopy C := turn_congruent _ _
  have hab : Disjoint (interior A) (interior B) := by
    simpa [A,B,doubleCopy,periodVec] using
      (article_clear (i := (false,0,0)) (j := (false,1,0)) (by decide))
  have hbc : Disjoint (interior B) (interior C) := by
    simpa [B,C,doubleCopy,periodVec] using
      (article_clear (i := (false,1,0)) (j := (true,0,0)) (by decide))
  have hca : Disjoint (interior C) (interior A) := by
    simpa [C,A,doubleCopy,periodVec] using
      (article_clear (i := (true,0,0)) (j := (false,0,0)) (by decide))
  have pa : center A = 0 := by
    rw [center,(ha.parameters (show A = closedCopy t origin from rfl)).1]
    rfl
  have pb : center B = horizontal := by
    simpa only [B,translate,IsometryEquiv.addLeft_apply,add_zero] using
      center_image (IsometryEquiv.addLeft horizontal)
  have pc : center C = offset := by
    let e := (IsometryEquiv.neg ℂ).trans (IsometryEquiv.addLeft offset)
    have he : C = e '' H := by
      change (fun z => offset-z) '' H = (fun z => offset+ -z) '' H
      simp only [sub_eq_add_neg]
    rw [he,center_image]
    change offset+ -(0:ℂ) = offset
    simp
  have direct : twice A B C = d*Y := by
    rw [twice,pa,pb,pc,sub_zero,sub_zero]
    simp [Pessimal.det,horizontal,offset]
  have ht : 0 < twice A B C := direct.trans_gt (mul_pos d_pos Y_pos)
  obtain ⟨ω,ea,eb,ec,_⟩ := represent ha hb hc hab hbc hca
  have hm : Marked ω (point A) (point B) (point C) := by
    rw [marked_iff,← ea,← eb,← ec]
    refine ⟨IsometryEquiv.refl ℂ,?_⟩
    change id '' H = H ∧ id '' B = B ∧ id '' C = C
    simp
  have h := hm.profile
  have ma := (ha.parameters ea).2
  have mb := (hb.parameters eb).2
  have mc := (hc.parameters ec).2
  have hx := (short_eq_flow h.a.1 ma mb).trans h.a.2.2
  have hy := (short_eq_flow h.b.1 mb mc).trans h.b.2.2
  have hz := (short_eq_flow h.c.1 mc ma).trans h.c.2.2
  refine ⟨⟨⟨ha,hb,hc,hab,hbc,hca,ht⟩,(length_eq _ _).trans_le h.a.2.1.le,
    (length_eq _ _).trans_le h.b.2.1.le,(length_eq _ _).trans_le h.c.2.1.le⟩,hx,hy,hz,?_⟩
  have harea := twice_area A B C
  rw [abs_of_pos ht,direct] at harea
  change shortObjective A B C = critical
  rw [shortObjective,hx,hy,hz,critical]
  linarith

variable {A B C : Set ℂ} {a b c : Choice}

/-- The low-score and sectorwise optimality hypotheses in the
    variation proof are consequences of global minimality. -/
theorem ShortMinimum.minimum (h : ShortMinimum A B C) (s : Choices A B C a b c) :
    (coordinates A B C a b c).Minimum (normalAngle A) (normalAngle B) (normalAngle C) := by
  obtain ⟨good,score⟩ := h.good s
  obtain ⟨hm,_,_,_,hv⟩ := short_model
  refine ⟨good,score.trans_le ((h.least _ _ _ hm).trans_eq hv),?_⟩
  intro r hr _ _ _
  obtain ⟨D,E,F,he,hs⟩ := realize_triple hr
  exact score.trans_le ((h.least D E F he).trans_eq hs)

/-- Motion lemma. Every minimizer over all orientations and all
    closed short sides has three actual contacts. -/
theorem ShortMinimum.contacts (h : ShortMinimum A B C) : ContactTriple A B C := by
  obtain ⟨a,b,c,s⟩ := h.toDirectTriple.choices
  have hm := h.minimum s
  have hx := (Beam.separation hm.first hm.fst).2.mpr hm.contact
  have hy := (Beam.separation hm.second hm.snd).2.mpr hm.rot.contact
  have hz := (Beam.separation hm.third hm.trd).2.mpr hm.rot.rot.contact
  rw [← h.first.place,← h.second.place] at hx
  rw [← h.second.place,← h.third.place] at hy
  rw [← h.third.place,← h.first.place] at hz
  exact ⟨h.toDirectTriple,hx,hy,hz⟩

/-- The minimum is attained. The lower bound here uses the later
    analysis of contact patterns. -/
theorem ShortTriple.lower (h : ShortTriple A B C) : critical ≤ shortObjective A B C := by
  obtain ⟨a,b,c,s⟩ := h.toDirectTriple.choices
  obtain ⟨good,score⟩ := h.good s
  exact good.lower.trans_eq score

theorem short_model_minimum :
    ShortMinimum H (translate horizontal H) (Pessimal.turn offset H) := by
  obtain ⟨hm,_,_,_,hv⟩ := short_model
  exact ⟨hm,fun _ _ _ h => hv.trans_le h.lower⟩

theorem ShortMinimum.value (h : ShortMinimum A B C) : shortObjective A B C = critical := by
  obtain ⟨hm,_,_,_,hv⟩ := short_model
  exact le_antisymm ((h.least _ _ _ hm).trans_eq hv) h.lower

end
end Pessimal.Seven.Three
