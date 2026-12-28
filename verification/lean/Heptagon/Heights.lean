module

public import Heptagon.Plane

@[expose] public section

/- Choose a generic height near the paraboloid on a finite set only.
   The actual points and polygons are never perturbed. -/
namespace Heptagon
noncomputable section
open Topology Filter

abbrev Heights := Pt → ℝ

def excess (h : Heights) (p q r s : Pt) :=
  turn p q r * (h s-h p) - turn p s r * (h q-h p) - turn p q s * (h r-h p)

@[fun_prop] theorem excess_cont (p q r s : Pt) :
    Continuous (fun h : Heights => excess h p q r s) := by unfold excess; fun_prop

theorem excess_flip (h : Heights) (p q r s : Pt) :
    excess h p q s r = -excess h p q r s := by
  unfold excess
  rw [turn_swap p r s]
  ring

theorem excess_cycle (h : Heights) (p q r s : Pt) :
    excess h q r p s = excess h p q r s := by
  unfold excess turn
  ring

structure Generic (P : Finset Pt) (h : Heights) : Prop where
  near : ∀ p ∈ P, |h p-pointSize p| < 1/2
  preserve : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P,
    0 ≤ excess h p q r s → 0 ≤ excess pointSize p q r s
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P,
    0 < turn p q r → s ≠ p → s ≠ q → s ≠ r → excess h p q r s ≠ 0

private theorem open_each {α β : Type} [TopologicalSpace β] (S : Finset α)
    (f : α → β → Prop) (ho : ∀ i, IsOpen {x | f i x}) :
    IsOpen {x | ∀ i ∈ S, f i x} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have eq : {x | ∀ j ∈ insert i S, f j x} =
        {x | f i x} ∩ {x | ∀ j ∈ S, f j x} := by
      ext x
      simp
    rw [eq]
    exact (ho i).inter ih

private theorem avoid_one {p q r s : Pt} (ht : 0 < turn p q r)
    (hp : s ≠ p) (hq : s ≠ q) (hr : s ≠ r)
    {U : Set Heights} (hu : IsOpen U) (ne : U.Nonempty) :
    ∃ h ∈ U, excess h p q r s ≠ 0 := by
  obtain ⟨g,hg⟩ := ne
  by_cases h : excess g p q r s = 0
  · let line : ℝ → Heights := fun x z => if z = s then g z+x else g z
    have hc : Continuous line := by
      apply continuous_pi
      intro z
      by_cases hzs : z = s
      · simp only [line, hzs, ite_true]
        fun_prop
      · simp only [line, ite_eq_right hzs]
        exact continuous_const
    have he : line 0 = g := by ext z; simp [line]
    have h0 : line 0 ∈ U := by rw [he]; exact hg
    have hn := (hc.tendsto 0).eventually (hu.eventually_mem h0)
    have hf : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨x,hx,hxt⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and hf).exists
    refine ⟨line x,hx,?_⟩
    have eq : excess (line x) p q r s = excess g p q r s + turn p q r*x := by
      simp only [excess,line,ite_eq_right hp.symm,ite_eq_right hq.symm,ite_eq_right hr.symm,ite_true]
      ring
    rw [eq,h,zero_add]
    exact (mul_pos ht hxt).ne'
  · exact ⟨g,hg,h⟩

private abbrev Quad := Pt × Pt × Pt × Pt
private def relevant (z : Quad) : Prop :=
  0 < turn z.1 z.2.1 z.2.2.1 ∧ z.2.2.2 ≠ z.1 ∧ z.2.2.2 ≠ z.2.1 ∧ z.2.2.2 ≠ z.2.2.1
private def testAt (z : Quad) (h : Heights) := excess h z.1 z.2.1 z.2.2.1 z.2.2.2

private theorem avoid_all (Q : Finset Quad) {U : Set Heights} (hu : IsOpen U)
    (ne : U.Nonempty) : ∃ h ∈ U, ∀ z ∈ Q, relevant z → testAt z h ≠ 0 := by
  classical
  induction Q using Finset.induction_on generalizing U with
  | empty => simpa using (show ∃ h, h ∈ U from ne)
  | @insert z Q _ ih =>
    by_cases hz : relevant z
    · obtain ⟨g,hg,he⟩ := avoid_one hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hu ne
      have op : IsOpen {h | testAt z h ≠ 0} :=
        isOpen_ne_fun (excess_cont _ _ _ _) continuous_const
      obtain ⟨h,hh,hk⟩ := ih (hu.inter op) ⟨g,hg,he⟩
      refine ⟨h,hh.1,?_⟩
      intro k eq rel
      rcases Finset.mem_insert.mp eq with rfl|hk'
      · exact hh.2
      · exact hk k hk' rel
    · obtain ⟨h,hh,hk⟩ := ih hu ne
      refine ⟨h,hh,?_⟩
      intro k eq rel
      rcases Finset.mem_insert.mp eq with rfl|hk'
      · exact (hz rel).elim
      · exact hk k hk' rel

set_option maxHeartbeats 900000 in
theorem generic_exists (P : Finset Pt) : ∃ h, Generic P h := by
  classical
  let V := {h : Heights | ∀ p ∈ P, |h p-pointSize p| < 1/2}
  have vo : IsOpen V := by
    apply open_each
    intro p
    exact isOpen_lt ((continuous_apply p).sub continuous_const).abs continuous_const
  have vf : pointSize ∈ V := by
    intro p _
    norm_num
  let Q : Finset Quad := P ×ˢ (P ×ˢ (P ×ˢ P))
  let W := {h : Heights | ∀ z ∈ Q, testAt z pointSize < 0 → testAt z h < 0}
  have wo : IsOpen W := by
    apply open_each
    intro z
    by_cases he : testAt z pointSize < 0
    · simp only [he,true_implies]
      exact isOpen_lt (excess_cont _ _ _ _) continuous_const
    · simp [he]
  have wf : pointSize ∈ W := fun _ _ h => h
  obtain ⟨h,hh,hg⟩ := avoid_all Q (vo.inter wo) ⟨pointSize,vf,wf⟩
  have mem (p q r s : Pt) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hs : s ∈ P) :
      (p,q,r,s) ∈ Q := by simp [Q,hp,hq,hr,hs]
  refine ⟨h,hh.1,?_,?_⟩
  · intro p hp q hq r hr s hs he
    by_contra! neg
    exact he.not_gt (hh.2 (p,q,r,s) (mem p q r s hp hq hr hs) neg)
  · intro p hp q hq r hr s hs ht a b c
    exact hg (p,q,r,s) (mem p q r s hp hq hr hs) ⟨ht,a,b,c⟩

end
end Heptagon
