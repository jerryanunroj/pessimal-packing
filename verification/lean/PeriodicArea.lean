module

public import PeriodicArea.Cover
public import PeriodicArea.Excess

@[expose] public section

/- The projected triangles partition the plane up to null boundaries.
Summing their intersections with all translates of one half-open
fundamental cell proves the exact area formula for the finite mesh. -/
namespace Pessimal.Averaging.H7.Triangulation.Enumeration
noncomputable section
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt liftPt_comp)
open PeriodicArea

variable {A : PlanePacking} {a b : ℂ} {n : ℕ} {T : Triangulation A a b} {M : Mesh A a b n}

private theorem same (h : T.Enumeration M) (hp : Seven.Periods A a b)
    {e f : Fin n × Fin 3} {k m : ℤ × ℤ}
    (h1 : liftPt a b k (M.x e) = liftPt a b m (M.x f))
    (h2 : liftPt a b k (M.y e) = liftPt a b m (M.y f))
    (h3 : liftPt a b k (M.z e) = liftPt a b m (M.z f)) : e.1 = f.1 ∧ k = m := by
  have cmp {p q : Pt} (he : liftPt a b k p = liftPt a b m q) :
      liftPt a b (-m+k) p = q := by
    rw [← liftPt_comp,he,liftPt_comp,neg_add_cancel,Seven.liftPt_zero]
  have ef := h.unique (cmp h1) (cmp h2) (cmp h3)
  subst f
  have eq := congrArg (fun p : Pt => cellIndex hp.indep p.asC) h1
  simp only [Seven.cellIndex_lift] at eq
  exact ⟨rfl,add_right_cancel eq⟩

theorem separate (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) (i j : Fin n) (k m : ℤ × ℤ)
    (x : ℂ) (hx : x ∈ translate (periodVec a b k) (piece M i))
    (hy : x ∈ translate (periodVec a b m) (piece M j)) : i = j ∧ k = m := by
  rw [piece,← tri_shift] at hx hy
  have h1 := (h.chosen (i,0)).lift hp k
  have h2 := (h.chosen (j,0)).lift hp m
  rcases overlap hSat h1 h2 hx hy with ⟨ea,eb,ec⟩ | ⟨ea,eb,ec⟩ | ⟨ea,eb,ec⟩
  · exact h.same hp (e:=(i,0)) (f:=(j,0)) (k:=k) (m:=m) ea.symm eb.symm ec.symm
  · exact h.same hp (e:=(i,1)) (f:=(j,0)) (k:=k) (m:=m) ea.symm eb.symm ec.symm
  · exact h.same hp (e:=(i,2)) (f:=(j,0)) (k:=k) (m:=m) ea.symm eb.symm ec.symm

/-- One representative of every periodic face has total area equal
to the area of a period. The mesh may use any translates of its faces. -/
theorem partition (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) (hne : Nonempty (Fin n)) :
    ∑ f, M.size f = |det a b| := by
  have he := sum_eq (S:=piece M) hp.indep (fun _ => tri_measurable_all _ _ _)
    (fun _ => tri_finite _ _ _) (h.separate hp hSat) (coverage M hp.indep hne)
  simpa only [piece_area] using he

end
end Pessimal.Averaging.H7.Triangulation.Enumeration
