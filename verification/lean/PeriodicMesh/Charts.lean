module

public import PeriodicMesh.Selected

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

namespace Triangulation

variable {T : Triangulation A a b}

def liftFlag (a b : ℂ) (k : ℤ × ℤ) (z : Flag) : Flag :=
  ⟨liftPt a b k z.p,liftPt a b k z.q,liftPt a b k z.r⟩

theorem liftFlag_zero (a b : ℂ) (z : Flag) : liftFlag a b 0 z = z := by
  simp [liftFlag]

theorem liftFlag_comp (a b : ℂ) (k l : ℤ × ℤ) (z : Flag) :
    liftFlag a b k (liftFlag a b l z) = liftFlag a b (k+l) z := by
  simp only [liftFlag,Seven.liftPt_comp]

def rotBy (z : Flag) : Fin 3 → Flag := ![z,z.rot,z.rot.rot]

theorem rotBy_add (z : Flag) (i j : Fin 3) :
    rotBy (rotBy z i) j = rotBy z (i+j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem liftFlag_rotBy (a b : ℂ) (k : ℤ × ℤ) (z : Flag) (i : Fin 3) :
    liftFlag a b k (rotBy z i) = rotBy (liftFlag a b k z) i := by
  fin_cases i <;> rfl

def Chosen (T : Triangulation A a b) (z : Flag) := T.Selected z.p z.q z.r

theorem Chosen.lift {z : Flag} (h : T.Chosen z) (hp : Seven.Periods A a b) (k : ℤ × ℤ) :
    T.Chosen (liftFlag a b k z) := Selected.lift h hp k

theorem Chosen.rotBy {z : Flag} (h : T.Chosen z) (i : Fin 3) : T.Chosen (rotBy z i) := by
  fin_cases i
  · exact h
  · exact Selected.rotate h
  · exact (Selected.rotate h).rotate

/- Pick the lexicographically first vertex. This comparison ignores
the choice of translate and is strict for distinct vertices. -/
private def Before (p q : Pt) : Prop := p.x < q.x ∨ p.x = q.x ∧ p.y < q.y

private theorem before_cases (h : p ≠ q) : Before p q ∨ Before q p := by
  rcases lt_trichotomy p.x q.x with hl|hx|hr
  · exact Or.inl (Or.inl hl)
  · rcases lt_or_gt_of_ne (show p.y ≠ q.y from fun hy => h (Pt.ext hx hy)) with hy|hy
    · exact Or.inl (Or.inr ⟨hx,hy⟩)
    · exact Or.inr (Or.inr ⟨hx.symm,hy⟩)
  · exact Or.inr (Or.inl hr)

private theorem Before.asymm (h : Before p q) (g : Before q p) : False := by
  rcases h with hl|⟨hx,hy⟩ <;> rcases g with gl|⟨gx,gy⟩ <;> linarith

private theorem Before.trans (h : Before p q) (g : Before q r) : Before p r := by
  rcases h with hl|⟨hx,hy⟩ <;> rcases g with gl|⟨gx,gy⟩
  · exact Or.inl (hl.trans gl)
  · exact Or.inl (hl.trans_eq gx)
  · exact Or.inl (hx.trans_lt gl)
  · exact Or.inr ⟨hx.trans gx,hy.trans gy⟩

private theorem Before.lift (h : Before p q) (a b : ℂ) (k : ℤ × ℤ) :
    Before (liftPt a b k p) (liftPt a b k q) := by
  simpa only [Before,Seven.liftPt,toPt,Pt.asC,Complex.add_re,Complex.add_im,
    add_lt_add_iff_left,add_right_inj] using h

private def Leading (z : Flag) : Prop := Before z.p z.q ∧ Before z.p z.r

private theorem Leading.lift {z : Flag} (h : Leading z) (a b : ℂ) (k : ℤ × ℤ) :
    Leading (liftFlag a b k z) := ⟨h.1.lift _ _ _,h.2.lift _ _ _⟩

private theorem leading_exists {z : Flag} (h : T.Chosen z) : ∃ i, Leading (rotBy z i) := by
  obtain ⟨hp,hq,hr⟩ := turn_ne (show T.Selected z.p z.q z.r from h).1.direct
  rcases before_cases hp with pq | qp
  · rcases before_cases hr with rp | pr
    · exact ⟨2,rp,rp.trans pq⟩
    · exact ⟨0,pq,pr⟩
  · rcases before_cases hq with qr | rq
    · exact ⟨1,qr,qp⟩
    · exact ⟨2,rq.trans qp,rq⟩

private theorem leading_index {z : Flag} (h : Leading z) (j : Fin 3)
    (hj : Leading (rotBy z j)) : j = 0 := by
  fin_cases j
  · rfl
  · exact (h.1.asymm hj.2).elim
  · exact (h.2.asymm hj.1).elim

private theorem leading_unique {z w : Flag} {i j : Fin 3}
    (hz : Leading z) (hw : Leading w) (he : rotBy z i = rotBy w j) : z = w ∧ i = j := by
  have hg := congrArg (fun u => rotBy u (-i)) he
  rw [rotBy_add,rotBy_add,add_neg_cancel] at hg
  change z = rotBy w (j + -i) at hg
  have hj := leading_index hw _ (hg ▸ hz)
  rw [hj] at hg
  exact ⟨hg,(sub_eq_zero.mp (show j-i=0 by rwa [sub_eq_add_neg])).symm⟩

/-- One representative per triangle modulo translation and cyclic order. -/
structure Chart (T : Triangulation A a b) (n : ℕ) where
  rep : Fin n → Flag
  chosen : ∀ f, T.Chosen (rep f)
  cover : ∀ {z}, T.Chosen z → ∃ (k : ℤ × ℤ) (e : Fin n × Fin 3),
    liftFlag a b k (rotBy (rep e.1) e.2) = z
  unique : ∀ {e f : Fin n × Fin 3} {k},
    liftFlag a b k (rotBy (rep e.1) e.2) = rotBy (rep f.1) f.2 → e = f

private def fronts (T : Triangulation A a b) : Finset Flag :=
  ((reps A a b).biUnion T.star).filter Leading

private theorem mem_fronts {z : Flag} (hSat : Saturated H (copies A)) :
    z ∈ fronts T ↔ z.p ∈ reps A a b ∧ T.Chosen z ∧ Leading z := by
  rw [fronts,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p,hp,hz⟩,hl⟩
    obtain ⟨h,rfl⟩ := (star_iff hSat).mp hz
    exact ⟨hp,h,hl⟩
  · rintro ⟨hp,h,hl⟩
    exact ⟨⟨z.p,hp,(star_iff hSat).mpr ⟨h,rfl⟩⟩,hl⟩

theorem chart (T : Triangulation A a b) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) : ∃ n, Nonempty (T.Chart n) := by
  let e := Fintype.equivFin ↥(fronts T)
  let w := fun i => (e.symm i).val
  have hw (i) := (mem_fronts hSat).mp (e.symm i).property
  refine ⟨_,⟨⟨w,fun i => (hw i).2.1,?_,?_⟩⟩⟩
  · intro z hz
    obtain ⟨i,hi⟩ := leading_exists hz
    let u := rotBy z i
    let k := cellIndex hp.indep u.p.asC
    let v := liftFlag a b (-k) u
    have hu : T.Chosen u := hz.rotBy i
    have hv : v ∈ fronts T := (mem_fronts hSat).mpr
      ⟨hp.reduced (show T.Selected u.p u.q u.r from hu).1.first,hu.lift hp _,hi.lift _ _ _⟩
    let j := e ⟨v,hv⟩
    have ew : w j = v := congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)
    refine ⟨k,(j,-i),?_⟩
    change liftFlag a b k (rotBy (w j) (-i)) = z
    rw [ew,liftFlag_rotBy]
    unfold v u
    rw [liftFlag_comp,add_neg_cancel,liftFlag_zero,rotBy_add,add_neg_cancel]
    rfl
  · rintro ⟨i,l⟩ ⟨j,m⟩ k he
    change liftFlag a b k (rotBy (w i) l) = rotBy (w j) m at he
    rw [liftFlag_rotBy] at he
    obtain ⟨hw',rfl⟩ := leading_unique ((hw i).2.2.lift a b k) (hw j).2.2 he
    have eq : liftPt a b k (w i).p = liftPt a b 0 (w j).p := by
      rw [Seven.liftPt_zero]
      exact congrArg Flag.p hw'
    have hk := (Seven.liftPt_unique hp.indep (Seven.mem_reps.mp (hw i).1).2
      (Seven.mem_reps.mp (hw j).1).2 eq).1
    rw [hk,liftFlag_zero] at hw'
    have hij : i = j := e.symm.injective (Subtype.ext hw')
    rw [hij]

end Triangulation

end
end Pessimal.Averaging.H7
