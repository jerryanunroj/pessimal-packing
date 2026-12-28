module

public import PeriodicMesh.Charts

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

/-- Compare two directed faces in the same translated coordinate frame. -/
theorem eq_lift {u v : Flag} {k l : ℤ × ℤ} (h : liftFlag a b k u = liftFlag a b l v) :
    liftFlag a b (-l + k) u = v := by
  have g := congrArg (liftFlag a b (-l)) h
  rw [liftFlag_comp,liftFlag_comp,neg_add_cancel,liftFlag_zero] at g
  exact g

namespace Chart

variable (C : T.Chart n)

def corner (e : Fin n × Fin 3) := rotBy (C.rep e.1) e.2

theorem selected (e : Fin n × Fin 3) :
    T.Selected (C.corner e).p (C.corner e).q (C.corner e).r :=
  (C.chosen e.1).rotBy e.2

theorem q_point (e : Fin n × Fin 3) :
    (C.corner (e.1,e.2+1)).p = (C.corner e).q := by
  obtain ⟨f,i⟩ := e
  fin_cases i <;> rfl

theorem r_point (e : Fin n × Fin 3) :
    (C.corner (e.1,e.2+2)).p = (C.corner e).r := by
  obtain ⟨f,i⟩ := e
  fin_cases i <;> rfl

def Opp (e f : Fin n × Fin 3) : Prop := ∃ k,
  liftPt a b k (C.corner f).p = (C.corner e).q ∧
  liftPt a b k (C.corner f).q = (C.corner e).p

theorem paired (hSat : Saturated H (copies A)) (e : Fin n × Fin 3) :
    ∃ f, C.Opp e f := by
  obtain ⟨s,hs⟩ := (C.selected e).opposite hSat
  obtain ⟨k,f,hf⟩ := C.cover (z := ⟨(C.corner e).q,(C.corner e).p,s⟩) hs
  exact ⟨f,k,congrArg Flag.p hf,congrArg Flag.q hf⟩

variable {C} {e f g : Fin n × Fin 3}

theorem Opp.symm (h : C.Opp e f) : C.Opp f e := by
  obtain ⟨k,hp,hq⟩ := h
  refine ⟨-k,?_,?_⟩
  · rw [← hq,Seven.liftPt_comp,neg_add_cancel,Seven.liftPt_zero]
  · rw [← hp,Seven.liftPt_comp,neg_add_cancel,Seven.liftPt_zero]

theorem Opp.unique (h : C.Opp e f) (h' : C.Opp e g)
    (hp : Seven.Periods A a b) (hSat : Saturated H (copies A)) : f = g := by
  obtain ⟨k,kp,kq⟩ := h
  obtain ⟨l,lp,lq⟩ := h'
  have hf := (C.selected f).lift hp k
  have hg := (C.selected g).lift hp l
  rw [kp,kq] at hf
  rw [lp,lq] at hg
  have he : liftFlag a b k (C.corner f) = liftFlag a b l (C.corner g) :=
    Heptagon.Flag.ext (kp.trans lp.symm) (kq.trans lq.symm) (hf.unique hg hSat)
  exact C.unique (eq_lift he)

variable (C)

def mate (hSat : Saturated H (copies A)) (e : Fin n × Fin 3) :=
  Classical.choose (C.paired hSat e)

theorem mate_spec (hSat : Saturated H (copies A)) (e : Fin n × Fin 3) :
    C.Opp e (C.mate hSat e) := Classical.choose_spec (C.paired hSat e)

theorem invol (hp : Seven.Periods A a b) (hSat : Saturated H (copies A)) :
    Function.Involutive (C.mate hSat) :=
  fun e => (C.mate_spec hSat _).unique (C.mate_spec hSat e).symm hp hSat

/-- The opposite side is represented once, making edge reversal
a permutation of the directed edges of the finite quotient. -/
def asMesh (hp : Seven.Periods A a b) (hSat : Saturated H (copies A)) : Mesh A a b n where
  points f i := (C.corner (f,i)).p
  valid f := (C.selected (f,0)).1
  twin := ⟨C.mate hSat,C.mate hSat,C.invol hp hSat,C.invol hp hSat⟩
  reverse e := by
    obtain ⟨k,hp',hq'⟩ := C.mate_spec hSat e
    refine ⟨k,?_,?_⟩
    · rw [C.q_point e]
      exact hp'
    · rw [C.q_point]
      exact hq'

theorem enumeration (hp : Seven.Periods A a b) (hSat : Saturated H (copies A)) :
    T.Enumeration (C.asMesh hp hSat) := by
  have ey (e) : (C.asMesh hp hSat).y e = (C.corner e).q := C.q_point e
  have ez (e) : (C.asMesh hp hSat).z e = (C.corner e).r := C.r_point e
  constructor
  · intro e
    rw [ey,ez]
    exact C.selected e
  · intro p q r h
    obtain ⟨k,e,he⟩ := C.cover (z := ⟨p,q,r⟩) h
    refine ⟨k,e,?_⟩
    rw [ey,ez]
    exact ⟨congrArg Flag.p he,congrArg Flag.q he,congrArg Flag.r he⟩
  · intro e f k he hf hg
    rw [ey,ey] at hf
    rw [ez,ez] at hg
    exact C.unique (k := k) (Heptagon.Flag.ext he hf hg)

end Chart

theorem Enumeration.nonempty {M : Mesh A a b n} (h : T.Enumeration M)
    (hSat : Saturated H (copies A)) : Nonempty (Fin n) := by
  obtain ⟨p,hp,_⟩ := covering hSat origin
  obtain ⟨q,r,hd⟩ := T.first_dart hSat hp
  obtain ⟨_,e,_⟩ := h.cover (T.selected_of_dart hSat hd)
  exact ⟨e.1⟩

theorem enumerate (T : Triangulation A a b) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) : ∃ n, ∃ M : Mesh A a b n, T.Enumeration M := by
  obtain ⟨n,⟨C⟩⟩ := T.chart hp hSat
  exact ⟨n,C.asMesh hp hSat,C.enumeration hp hSat⟩

end Triangulation

end
end Pessimal.Averaging.H7
