module

public import PeriodicMesh.Equality
public import PeriodicMesh.Prescribed

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

variable {S : Set (Set ℂ)} {c : ℝ → ℂ}

/-- Choose a periodic Delaunay triangulation and enumerate all directed
corners modulo the prescribed periods. In this finite list each edge has
two opposite occurrences and each vertex has total angle 2π. -/
theorem triangulate (hp : Seven.Periods A a b) (hw : Wide a b 10)
    (hs : Saturated H (copies A)) :
    ∃ (T : Triangulation A a b) (n : ℕ) (M : Mesh A a b n),
      T.Enumeration M ∧ M.Layout hp ∧ Function.Involutive M.twin ∧ (∀ e, M.twin e ≠ e) ∧
      n = 2 * count (copies A) a b ∧ (M.data hp).Matches (copies A) a b ∧
      (M.data hp).Plan critical ∧
      ∀ c, densityOf (copies A) c < density ↔ (M.data hp).SomeStrict critical := by
  obtain ⟨T⟩ := exists_tri hp hw
  obtain ⟨n,M,h⟩ := T.enumerate hp hs
  have hl := h.layout hp hs
  refine ⟨T,n,M,h,hl,h.involutive hp hs,M.no_fixed,?_,M.compatible hp hl,
    M.plan hp hs,M.strict hp hl hs⟩
  rw [M.faces_twice hp hl,count_centers hp]

/-- No external existence or general-position hypothesis is needed. -/
theorem geometry : GeometryInput := by
  intro A a b hp hw hs
  obtain ⟨_,n,M,_,hl,_⟩ := triangulate hp hw hs
  exact ⟨n,M,hl⟩

/-- A finite paired-transfer plan for every saturated doubly periodic
packing, without changing its prescribed wide periods or its orbit count. -/
theorem transfer_plans : TransferInput H critical 10 :=
  transfer_of_geometry geometry

/-- The averaging argument with all its geometric hypotheses discharged.
The upper bound is uniform in the moving center of the observation disk. -/
theorem paired_transfer :
    packingDensity H ≤ density ∧ ∀ S, Family H S → ∀ c, densityOf S c ≤ density := by
  rw [← density_ratio]
  exact average Seven.H_body critical_pos transfer_plans

theorem paired_saturated (hf : Family H S) (hp : DoublyPeriodic S)
    (hd : densityOf S c = density) : Saturated H S :=
  saturated_of_max Seven.H_body hf hp (c := c)
    (fun _ ht _ => (paired_transfer.2 _ ht c).trans_eq hd.symm)

/-- At the optimum every Delaunay triple is a model triangle, for any
choice of periods. There is no fourth center on its circumcircle.
Every directed transfer vanishes individually. -/
theorem equality_everywhere (hp : Seven.Periods A a b) (hd : densityOf (copies A) c = density)
    (hf : Face A p q r) :
    score A p q r = critical ∧ Model A p q r ∧ credit A.mark p q r = 0 ∧
    (∀ s ∈ A.centers, excess pointSize p q r s = 0 → s=p ∨ s=q ∨ s=r) ∧
    (∃! s, Face A q p s) ∧
    (∀ s, Face A q p s → credit A.mark p q r + credit A.mark q p s = 0) := by
  have hs := paired_saturated (family A) (periods hp).periodic hd
  obtain ⟨x,y,hxy,hw⟩ := sparse hp 10
  obtain ⟨T,_,_,h,_⟩ := triangulate hxy hw hs
  obtain ⟨he,hm,hz⟩ := h.every_face hxy hs hd hf
  refine ⟨he,hm,hz,fun _ hg => hm.no_tie hf hg,?_,?_⟩
  · obtain ⟨s,g⟩ := (h.all_selected hxy hs hd hf).opposite hs
    exact ⟨s,g.1,fun _ hu => (h.all_selected hxy hs hd hu).unique g hs⟩
  · intro s g
    rw [hz,(h.every_face hxy hs hd g).2.2,zero_add]

/-- A maximizing periodic family is saturated. Its actual mesh attains
both transfer inequalities at every occurrence, and the equalities
extend to every empty-circumdisk triangle of centers. -/
theorem paired_maximizer (hf : Family H S) (hp : DoublyPeriodic S)
    (hd : densityOf S c = density) :
    Saturated H S ∧
    ∃ (A : PlanePacking) (a b : ℂ) (_ : S = copies A) (h : Seven.Periods A a b)
      (T : Triangulation A a b) (n : ℕ) (M : Mesh A a b n),
      Wide a b 10 ∧ T.Enumeration M ∧ M.Layout h ∧ n = 2 * count S a b ∧
      (M.data h).Plan critical ∧ (M.data h).Tight critical ∧
      (∀ p q r, Face A p q r → score A p q r = critical ∧ Model A p q r) ∧
      (∀ p q r s, Face A p q r → Face A q p s →
        credit A.mark p q r + credit A.mark q p s = 0) := by
  have hs := paired_saturated hf hp hd
  obtain ⟨A,a,b,ha,rfl⟩ := Seven.represent (Seven.family_H hf) hp
  obtain ⟨x,y,hxy,hw⟩ := sparse ha 10
  obtain ⟨T,n,M,h,hl,_,_,hc,_,ht,_⟩ := triangulate hxy hw hs
  refine ⟨hs,A,x,y,rfl,hxy,T,n,M,hw,h,hl,hc,ht,(M.rigidity hxy hl hs hd).1,?_,?_⟩
  · intro p q r g
    exact ⟨h.score_eq hxy hs hd (h.all_selected hxy hs hd g),(h.every_face hxy hs hd g).2.1⟩
  · intro p q r s g g'
    rw [(h.every_face hxy hs hd g).2.2,(h.every_face hxy hs hd g').2.2,zero_add]

end
end Pessimal.Averaging.H7
