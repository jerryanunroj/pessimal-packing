module

public import PeriodicMesh.Basic

@[expose] public section

/- Perturb the lifting height by the same small amount on every member
   of one center orbit. The finite tests are made on the union of the
   radius-four patches about the period representatives. The actual
   points and heptagons never move. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Topology Filter
open Heptagon hiding Family densityOf turn det
open Seven (liftPt reps reduced)

namespace Perturbation

/-- f records the orbit representative. w is an auxiliary real height
    on representatives, to be added to the squared norm. -/
def height (f : Pt → Pt) (w : Heights) : Heights := fun p => pointSize p + w (f p)

theorem continuous (f : Pt → Pt) : Continuous (height f) := by
  apply continuous_pi
  intro p
  exact continuous_const.add (continuous_apply _)

private theorem open_each {X Y : Type} [TopologicalSpace Y] (S : Finset X)
    (g : X → Y → Prop) (ho : ∀ i, IsOpen {x | g i x}) :
    IsOpen {x | ∀ i ∈ S, g i x} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have eq : {x | ∀ j ∈ insert i S, g j x} =
        {x | g i x} ∩ {x | ∀ j ∈ S, g j x} := by ext x; simp
    rw [eq]
    exact (ho i).inter ih

/-- Moving only the orbit of the fourth point tilts an equality by a
    nonzero multiple of the center triangle's signed area. -/
private theorem avoid_one {f : Pt → Pt} {p q r s : Pt} (ht : 0 < Heptagon.turn p q r)
    (hp : f s ≠ f p) (hq : f s ≠ f q) (hr : f s ≠ f r)
    {U : Set Heights} (hu : IsOpen U) (ne : U.Nonempty) :
    ∃ w ∈ U, excess (height f w) p q r s ≠ 0 := by
  obtain ⟨w,hw⟩ := ne
  by_cases he : excess (height f w) p q r s = 0
  · let line : ℝ → Heights := fun x z => if z = f s then w z+x else w z
    have hc : Continuous line := by
      apply continuous_pi
      intro z
      by_cases h : z = f s
      · simp only [line,h,ite_true]
        fun_prop
      · simp only [line,ite_eq_right h]
        exact continuous_const
    have h₀ : line 0 = w := by ext z; simp [line]
    have hn := (hc.tendsto 0).eventually (hu.eventually_mem (show line 0 ∈ U by rwa [h₀]))
    have hf : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨x,hx,hxt⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and hf).exists
    refine ⟨line x,hx,?_⟩
    have eq : excess (height f (line x)) p q r s =
        excess (height f w) p q r s + Heptagon.turn p q r*x := by
      simp only [excess,height,line,ite_eq_right hp.symm,ite_eq_right hq.symm,
        ite_eq_right hr.symm,ite_true]
      ring
    rw [eq,he,zero_add]
    exact (mul_pos ht hxt).ne'
  · exact ⟨w,hw,he⟩

private abbrev Quad := Pt × Pt × Pt × Pt
private def relevant (f : Pt → Pt) (z : Quad) : Prop :=
  0 < Heptagon.turn z.1 z.2.1 z.2.2.1 ∧
    f z.2.2.2 ≠ f z.1 ∧ f z.2.2.2 ≠ f z.2.1 ∧ f z.2.2.2 ≠ f z.2.2.1
private def test (z : Quad) (h : Heights) := excess h z.1 z.2.1 z.2.2.1 z.2.2.2

private theorem avoid_all (f : Pt → Pt) (Q : Finset Quad) {U : Set Heights}
    (hu : IsOpen U) (ne : U.Nonempty) :
    ∃ w ∈ U, ∀ z ∈ Q, relevant f z → test z (height f w) ≠ 0 := by
  classical
  induction Q using Finset.induction_on generalizing U with
  | empty => simpa using (show ∃ w, w ∈ U from ne)
  | @insert z Q _ ih =>
    by_cases hz : relevant f z
    · obtain ⟨w,hw,he⟩ := avoid_one hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hu ne
      have hop : IsOpen {g | test z (height f g) ≠ 0} :=
        isOpen_ne_fun ((excess_cont _ _ _ _).comp (continuous f)) continuous_const
      obtain ⟨g,hg,hk⟩ := ih (hu.inter hop) ⟨w,hw,he⟩
      refine ⟨g,hg.1,?_⟩
      intro i hi hrel
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hg.2
      · exact hk i hi hrel
    · obtain ⟨g,hg,hk⟩ := ih hu ne
      refine ⟨g,hg,?_⟩
      intro i hi hrel
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact (hz hrel).elim
      · exact hk i hi hrel

/-- One choice of weights works on all subpatches in which no two
    points represent the same orbit. -/
theorem choose (f : Pt → Pt) (P : Finset Pt) :
    ∃ w : Heights, ∀ S : Finset Pt, S ⊆ P → Set.InjOn f (S : Set Pt) →
      Generic S (height f w) := by
  classical
  let V := {w : Heights | ∀ p ∈ P, |w (f p)| < 1/2}
  have vo : IsOpen V := by
    apply open_each
    intro p
    exact isOpen_lt (continuous_apply _).abs continuous_const
  have vf : (0:Heights) ∈ V := by intro p _; norm_num
  let Q : Finset Quad := P ×ˢ (P ×ˢ (P ×ˢ P))
  let W := {w : Heights | ∀ z ∈ Q, test z pointSize < 0 → test z (height f w) < 0}
  have wo : IsOpen W := by
    apply open_each
    intro z
    by_cases he : test z pointSize < 0
    · simp only [he,true_implies]
      exact isOpen_lt ((excess_cont _ _ _ _).comp (continuous f)) continuous_const
    · simp [he]
  have wf : (0:Heights) ∈ W := by
    have he : height f 0 = pointSize := by ext; simp [height]
    intro z _ h
    rwa [he]
  obtain ⟨w,hw,hg⟩ := avoid_all f Q (vo.inter wo) ⟨0,vf,wf⟩
  refine ⟨w,fun S hs hi => ?_⟩
  have mem (p q r s : Pt) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hu : s ∈ S) :
      (p,q,r,s) ∈ Q := by simp [Q,hs hp,hs hq,hs hr,hs hu]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    simpa [height] using hw.1 p (hs hp)
  · intro p hp q hq r hr s hu he
    by_contra! neg
    exact he.not_gt (hw.2 (p,q,r,s) (mem p q r s hp hq hr hu) neg)
  · intro p hp q hq r hr s hu ht a b c
    exact hg (p,q,r,s) (mem p q r s hp hq hr hu)
      ⟨ht,fun e => a (hi hu hp e),fun e => b (hi hu hq e),fun e => c (hi hu hr e)⟩

variable {A : PlanePacking} {a b : ℂ}

theorem base_lift (a b : ℂ) (k : ℤ × ℤ) (p q r s : Pt) :
    excess pointSize (liftPt a b k p) (liftPt a b k q)
      (liftPt a b k r) (liftPt a b k s) = excess pointSize p q r s := by
  simp only [excess,pointSize,liftPt,toPt,Pt.asC,Complex.add_re,Complex.add_im]
  unfold Heptagon.turn
  ring

theorem equivariant (hd : Pessimal.det a b ≠ 0) (w : Heights) (k : ℤ × ℤ) (p q r s : Pt) :
    excess (height (reduced hd) w) (liftPt a b k p) (liftPt a b k q)
      (liftPt a b k r) (liftPt a b k s) = excess (height (reduced hd) w) p q r s := by
  have he := base_lift a b k p q r s
  simp only [excess,height,Seven.liftPt_turn,Seven.reduced_lift] at he ⊢
  linarith only [he]

theorem inject_patch (hd : Pessimal.det a b ≠ 0) (hw : Wide a b 10) (p : Pt) :
    Set.InjOn (reduced hd) (near A p : Set Pt) := by
  intro x hx y hy he
  let i := cellIndex hd x.asC
  let j := cellIndex hd y.asC
  have eq : liftPt a b (i-j) y = x := by
    rw [← Seven.lift_reduced hd y,← he,Seven.liftPt_comp]
    unfold j
    rw [sub_add_cancel]
    exact Seven.lift_reduced hd x
  have hij : i-j = 0 := by
    by_contra hne
    have hh := hw (i-j) hne
    have hb := d2_triangle y x p
    rw [d2_symm y p,d2_symm x p] at hb
    have hc : d2 y x ≤ 64 := by
      linarith only [hb,(mem_near.mp hx).2,(mem_near.mp hy).2]
    rw [Seven.d2_complex,← eq,Seven.liftPt_asC,add_sub_cancel_right] at hc
    nlinarith only [hh,hc]
  rwa [hij,Seven.liftPt_zero,eq_comm] at eq

theorem unshift {h : Heights} (hnear : ∀ k p,
    h (liftPt a b k p)-pointSize (liftPt a b k p) = h p-pointSize p)
    (htrans : ∀ k p q r s, excess h (liftPt a b k p) (liftPt a b k q)
      (liftPt a b k r) (liftPt a b k s) = excess h p q r s)
    (S U : Finset Pt) (k : ℤ × ℤ) (inc : ∀ x ∈ S, liftPt a b k x ∈ U)
    (hg : Generic U h) : Generic S h := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [← hnear k]
    exact hg.near _ (inc _ hp)
  · intro p hp q hq r hr s hs he
    rw [← base_lift a b k]
    exact hg.preserve _ (inc _ hp) _ (inc _ hq) _ (inc _ hr) _ (inc _ hs) (by rw [htrans]; exact he)
  · intro p hp q hq r hr s hs ht ep eq er
    rw [← htrans k]
    have hi := Seven.liftPt_inj a b k
    exact hg.unique _ (inc _ hp) _ (inc _ hq) _ (inc _ hr) _ (inc _ hs)
      (by rw [Seven.liftPt_turn]; exact ht) (hi.ne ep) (hi.ne eq) (hi.ne er)

end Perturbation

open Perturbation

theorem exists_tri {A : PlanePacking} {a b : ℂ} (hp : Seven.Periods A a b)
    (hw : Wide a b 10) : Nonempty (Triangulation A a b) := by
  let P := (reps A a b).biUnion (near A)
  obtain ⟨w,hg⟩ := Perturbation.choose (reduced hp.indep) P
  refine ⟨⟨height (reduced hp.indep) w,?_,equivariant hp.indep w⟩⟩
  intro p hm
  let k := -cellIndex hp.indep p.asC
  have hs : near A (reduced hp.indep p) ⊆ P :=
    Finset.subset_biUnion_of_mem (near A) (hp.reduced hm)
  have hn (k p) : height (reduced hp.indep) w (liftPt a b k p) - pointSize (liftPt a b k p) =
      height (reduced hp.indep) w p - pointSize p := by
    simp only [height,Seven.reduced_lift,add_sub_cancel_left]
  apply unshift hn (equivariant hp.indep w) _ _ k _ (hg _ hs (inject_patch hp.indep hw _))
  intro x hx
  have he := mem_near.mp hx
  refine mem_near.mpr ⟨hp.mem k _ he.1,?_⟩
  change d2 (liftPt a b k p) (liftPt a b k x) ≤ 16
  rw [Seven.liftPt_isometry]
  exact he.2

end
end Pessimal.Averaging.H7
