module

public import PeriodicMesh.Selected
public import PeriodicStars.Angles

@[expose] public section

/- Match directed corners modulo periods with actual rays in each
   representative's finite star. The translation is determined by
   the first point of the corner, including on cell boundaries. -/
namespace Pessimal.Averaging.H7.Triangulation.Enumeration
noncomputable section
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)

variable {A : PlanePacking} {a b : ℂ} {n : ℕ}
variable {T : Triangulation A a b} {M : Mesh A a b n}

/-- Shift all three vertices by the same period, putting the base
    of the directed corner in the chosen half-open cell. -/
def corner (M : Mesh A a b n) (hp : Seven.Periods A a b) (e : Fin n × Fin 3) : Flag :=
  let k := -cellIndex hp.indep (M.x e).asC
  ⟨liftPt a b k (M.x e),liftPt a b k (M.y e),liftPt a b k (M.z e)⟩

theorem corner_mem (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hs : Saturated H (copies A)) (v : ↥(reps A a b)) (e : Fin n × Fin 3) :
    corner M hp e ∈ T.star v.val ↔ M.label hp e = v := by
  rw [star_iff hs]
  exact ⟨fun hw => Subtype.ext hw.2,fun he =>
    ⟨(h.chosen e).lift hp (-cellIndex hp.indep (M.x e).asC),congrArg Subtype.val he⟩⟩

theorem corner_injective (h : T.Enumeration M) (hp : Seven.Periods A a b) :
    Function.Injective (corner M hp) := by
  intro e f he
  let i := -cellIndex hp.indep (M.x e).asC
  let j := -cellIndex hp.indep (M.x f).asC
  have undo {p q : Pt} (eq : liftPt a b i p = liftPt a b j q) : liftPt a b (i-j) p = q := by
    apply Seven.liftPt_inj a b j
    rw [Seven.liftPt_comp,show j+(i-j) = i by abel,eq]
  exact h.unique (k := i-j) (undo (congrArg Flag.p he)) (undo (congrArg Flag.q he))
    (undo (congrArg Flag.r he))

theorem corner_preimage (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hs : Saturated H (copies A)) (v : ↥(reps A a b)) {z : Flag} (hz : z ∈ T.star v.val) :
    ∃ e, corner M hp e = z := by
  obtain ⟨hw,hz'⟩ := (star_iff hs).mp hz
  obtain ⟨k,e,he,hf,hg⟩ := h.cover hw
  have hv : cellIndex hp.indep v.val.asC = 0 :=
    (mem_translate_cell_iff hp.indep).mp (by simpa using (Seven.mem_reps.mp v.property).2)
  rw [← hz',← he,Seven.cellIndex_lift] at hv
  have hk : k = -cellIndex hp.indep (M.x e).asC := eq_neg_of_add_eq_zero_left hv
  rw [hk] at he hf hg
  exact ⟨e,Heptagon.Flag.ext he hf hg⟩

theorem corner_angle (M : Mesh A a b n) (hp : Seven.Periods A a b) (e : Fin n × Fin 3) :
    M.angle e = theta (corner M hp e).r (corner M hp e).p (corner M hp e).q := by
  simp only [Mesh.angle,theta,shiftIndex,corner,Seven.liftPt_arg]

theorem starSum (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hs : Saturated H (copies A)) (v : ↥(reps A a b)) :
    (∑ e, if M.label hp e = v then M.angle e else 0) = 2 * Real.pi := by
  rw [← Finset.sum_filter,← T.angle_sum hs (Seven.mem_reps.mp v.property).1]
  refine Finset.sum_bij (fun e _ => corner M hp e) ?_ ?_ ?_ (fun e _ => corner_angle M hp e)
  · intro e he
    exact (h.corner_mem hp hs v e).mpr (Finset.mem_filter.mp he).2
  · exact fun _ _ _ _ he => h.corner_injective hp he
  · intro z hz
    obtain ⟨e,he⟩ := h.corner_preimage hp hs v hz
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h.corner_mem hp hs v e).mp (by rwa [he])⟩,he⟩

end
end Pessimal.Averaging.H7.Triangulation.Enumeration
