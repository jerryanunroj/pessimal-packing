module

public import PeriodicMesh.Opposite
public import PeriodicStars
public import PeriodicArea

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

open MeasureTheory PeriodicArea

variable {T : Triangulation A a b} {M : Mesh A a b n} {c : ℝ → ℂ}

theorem score_rotate (A : PlanePacking) (p q r : Pt) :
    score A q r p = score A p q r := by
  rw [score,score,turn_cycle]
  ring

theorem score_lift (hp : Seven.Periods A a b) (k : ℤ × ℤ) (p q r : Pt) :
    score A (liftPt a b k p) (liftPt a b k q) (liftPt a b k r) = score A p q r := by
  simp only [score,Seven.liftPt_turn,hp.credit_eq]

theorem Mesh.corner_score (M : Mesh A a b n) (hp : Seven.Periods A a b) (e : Fin n × Fin 3) :
    score A (M.x e) (M.y e) (M.z e) = (M.data hp).corrected e.1 := by
  rw [M.adjusted]
  obtain ⟨f,i⟩ := e
  fin_cases i
  · rfl
  · exact score_rotate A (M.points f 0) (M.points f 1) (M.points f 2)
  · exact (score_rotate A (M.points f 1) (M.points f 2) (M.points f 0)).trans
      (score_rotate A (M.points f 0) (M.points f 1) (M.points f 2))

namespace Triangulation.Enumeration

theorem layout (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) : M.Layout hp :=
  ⟨h.starSum hp hSat,h.partition hp hSat (h.nonempty hSat)⟩

/-- The finite equality conclusion holds on every translate of every
chosen face, and in all cyclic orders. -/
theorem score_eq (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) (hd : densityOf (copies A) c = density)
    (hf : T.Selected p q r) : score A p q r = critical := by
  obtain ⟨k,e,rfl,rfl,rfl⟩ := h.cover hf
  rw [score_lift hp,M.corner_score hp]
  exact (M.rigidity hp (h.layout hp hSat) hSat hd).1.1 _

theorem selected_model (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) (hd : densityOf (copies A) c = density)
    (hf : T.Selected p q r) : Model A p q r :=
  (hf.1.local_bound hSat).2.mp (h.score_eq hp hSat hd hf)

private theorem selected_permutation {u v w : Pt}
    (h : T.Selected u v w) (hf : Face A p q r)
    (hp : p=u ∨ p=v ∨ p=w) (hq : q=u ∨ q=v ∨ q=w) (hr : r=u ∨ r=v ∨ r=w) :
    T.Selected p q r := by
  have h1 := h.1.direct
  have h2 := hf.direct
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> rcases hr with hr|hr|hr <;>
    subst p <;> subst q <;> subst r <;>
    first | exact h | exact h.rotate | exact h.rotate.rotate |
      (exfalso; unfold Heptagon.turn at h1 h2; linarith only [h1,h2])

/-- Every open empty-disk triangle overlaps the interior of a selected
triangle. Their primary supporting planes agree. At equality the selected
one is a model, so no fourth center can be on this plane. Thus in a
maximizer every Delaunay triple was already selected. -/
theorem all_selected (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) (hd : densityOf (copies A) c = density)
    (hf : Face A p q r) : T.Selected p q r := by
  have hv : volume (tri p.asC q.asC r.asC) ≠ 0 := by
    intro hv
    have he := tri_area p.asC q.asC r.asC
    rw [area,measureReal_def,hv,ENNReal.toReal_zero,mul_zero] at he
    exact (abs_pos.mpr hf.direct.ne').ne he
  obtain ⟨x,hx,f,k,hk⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv
    (ae_restrict_of_ae (coverage M hp.indep (h.nonempty hSat)))
  rw [piece,← tri_shift] at hk
  have hg := (h.chosen (f,0)).lift hp k
  obtain ⟨h₁,h₂,h₃⟩ := tied_faces hg.1 hf hk hx
  have hu := h.selected_model hp hSat hd hg
  exact selected_permutation hg hf (hu.no_tie hg.1 hf.first h₁) (hu.no_tie hg.1 hf.second h₂)
    (hu.no_tie hg.1 hf.third h₃)

theorem every_face (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) (hd : densityOf (copies A) c = density)
    (hf : Face A p q r) : score A p q r = critical ∧ Model A p q r ∧
      credit A.mark p q r = 0 := by
  have hs := h.all_selected hp hSat hd hf
  have hm := h.selected_model hp hSat hd hs
  exact ⟨h.score_eq hp hSat hd hs,hm,hm.credit_zero⟩

end Triangulation.Enumeration

end
end Pessimal.Averaging.H7
