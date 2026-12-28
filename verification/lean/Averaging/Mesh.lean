module

public import Averaging.Faces
public import Mathlib.Tactic.FinCases

@[expose] public section

/- A finite list of oriented plane triangles representing periodic faces,
with edges matched after translating one of the occurrences. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)

structure Mesh (A : PlanePacking) (a b : ℂ) (n : ℕ) where
  points : Fin n → Fin 3 → Pt
  valid : ∀ f, Face A (points f 0) (points f 1) (points f 2)
  twin : Equiv.Perm (Fin n × Fin 3)
  reverse : ∀ e, ∃ k : ℤ × ℤ,
    liftPt a b k (points (twin e).1 (twin e).2) = points e.1 (e.2+1) ∧
    liftPt a b k (points (twin e).1 ((twin e).2+1)) = points e.1 e.2

variable {A : PlanePacking} {a b : ℂ} {n : ℕ}

namespace Mesh

variable (M : Mesh A a b n)

def x (e : Fin n × Fin 3) : Pt := M.points e.1 e.2
def y (e : Fin n × Fin 3) : Pt := M.points e.1 (e.2+1)
def z (e : Fin n × Fin 3) : Pt := M.points e.1 (e.2+2)

theorem face (e : Fin n × Fin 3) : Face A (M.x e) (M.y e) (M.z e) := by
  obtain ⟨f,i⟩ := e
  fin_cases i
  · exact M.valid f
  · exact (M.valid f).rotate
  · exact (M.valid f).rotate.rotate

def size (f : Fin n) :=
  Heptagon.turn (M.points f 0) (M.points f 1) (M.points f 2) / 2

def pay (e : Fin n × Fin 3) := credit A.mark (M.x e) (M.y e) (M.z e)

def angle (e : Fin n × Fin 3) := theta (M.z e) (M.x e) (M.y e)

/-- Assign each corner to the actual representative of its center orbit. -/
def label (h : Seven.Periods A a b) (e : Fin n × Fin 3) : ↥(reps A a b) :=
  ⟨Seven.reduced h.indep (M.x e),h.reduced (M.face e).first⟩

def data (h : Seven.Periods A a b) : Data (↥(reps A a b)) (Fin n) :=
  ⟨M.label h,M.angle,M.size,M.pay,M.twin⟩

theorem angle_sum (f : Fin n) : ∑ i, M.angle (f,i) = Real.pi := by
  rw [Fin.sum_univ_three]
  exact theta_sum (M.valid f).rotate.rotate.direct

theorem adjusted (h : Seven.Periods A a b) (f : Fin n) :
    (M.data h).corrected f = score A (M.points f 0) (M.points f 1) (M.points f 2) := by
  rw [Data.corrected,Fin.sum_univ_three]
  change M.size f + (M.pay (f,0) + M.pay (f,1) + M.pay (f,2)) =
    M.size f + M.pay (f,0) + M.pay (f,1) + M.pay (f,2)
  ring

theorem cancel (h : Seven.Periods A a b) (e : Fin n × Fin 3) :
    M.pay e + M.pay (M.twin e) ≤ 0 := by
  obtain ⟨k,he,hf⟩ := M.reverse e
  change liftPt a b k (M.x (M.twin e)) = M.y e at he
  change liftPt a b k (M.y (M.twin e)) = M.x e at hf
  have ht := (M.face (M.twin e)).direct
  rw [← Seven.liftPt_turn a b k,he,hf] at ht
  have hs := h.mem k _ (M.face (M.twin e)).third
  unfold pay
  rw [← h.credit_eq k (M.x (M.twin e)),he,hf]
  exact (M.face e).cancellation hs ht

/-- Neither inequality in (transferplan) is a hypothesis on Mesh. -/
theorem plan (h : Seven.Periods A a b) (hs : Saturated H (copies A)) :
    (M.data h).Plan critical := by
  refine ⟨fun f => ?_,M.cancel h⟩
  rw [M.adjusted]
  exact ((M.valid f).local_bound hs).1

/-- The remaining two bookkeeping hypotheses say that the incident
angles at each orbit sum to a full turn and that the chosen faces have
the area of one period. -/
structure Layout (M : Mesh A a b n) (h : Seven.Periods A a b) : Prop where
  star : ∀ v, (∑ e, if M.label h e = v then M.angle e else 0) = 2*Real.pi
  partition : ∑ f, M.size f = |det a b|

theorem compatible (h : Seven.Periods A a b) (hl : M.Layout h) :
    (M.data h).Matches (copies A) a b := by
  refine ⟨⟨M.angle_sum,?_⟩,?_,hl.partition⟩
  · intro v
    rw [← hl.star v]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : M.label h e = v <;> simp [data,he]
  · rw [Fintype.card_coe]
    exact count_centers h

theorem faces_twice (h : Seven.Periods A a b) (hl : M.Layout h) :
    n = 2 * (reps A a b).card := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (M.compatible h hl).toAngles.card

theorem upper (h : Seven.Periods A a b) (hl : M.Layout h)
    (hs : Saturated H (copies A)) (c : ℝ → ℂ) :
    densityOf (copies A) c ≤ density :=
  ((M.plan h hs).density_le (M.compatible h hl) critical_pos Seven.H_body (family A)
    (periods h) c).trans_eq density_ratio

theorem strict (h : Seven.Periods A a b) (hl : M.Layout h)
    (hs : Saturated H (copies A)) (c : ℝ → ℂ) :
    densityOf (copies A) c < density ↔ (M.data h).SomeStrict critical := by
  rw [← density_ratio]
  exact (M.plan h hs).density_lt (M.compatible h hl) critical_pos Seven.H_body (family A)
    (periods h) c

/-- At the claimed value all paired transfers cancel and every marked
triangle is a model triangle in one of its six labelings. -/
theorem rigidity (h : Seven.Periods A a b) (hl : M.Layout h)
    (hs : Saturated H (copies A)) {c : ℝ → ℂ} (hd : densityOf (copies A) c = density) :
    (M.data h).Tight critical ∧
      ∀ f, Model A (M.points f 0) (M.points f 1) (M.points f 2) := by
  have ht := ((M.plan h hs).density_eq (M.compatible h hl) critical_pos Seven.H_body (family A)
    (periods h) c).mp (hd.trans density_ratio.symm)
  exact ⟨ht,fun f => ((M.valid f).local_bound hs).2.mp
    ((M.adjusted h f).symm.trans (ht.1 f))⟩

end Mesh

/-- Existence of the indicated finite periodic triangulation data.
This hypothesis contains no transfer estimates. -/
def GeometryInput : Prop :=
  ∀ A a b, ∀ h : Seven.Periods A a b, Wide a b 10 → Saturated H (copies A) →
    ∃ n, ∃ M : Mesh A a b n, M.Layout h

theorem periodic_of_geometry (g : GeometryInput) : PeriodicBound H density := by
  apply periodic_of_saturated Seven.H_body 10
  intro S a b hs hp _ hSat
  obtain ⟨A,u,v,ha,rfl⟩ := Seven.represent (Seven.family_H hs) hp.periodic
  obtain ⟨x,y,hxy,hw⟩ := sparse ha 10
  obtain ⟨n,M,hl⟩ := g A x y hxy hw hSat
  exact M.upper hxy hl hSat _

/-- The local inequalities and finite averaging give the global bound
under the geometric input alone, independently of the global theorem. -/
theorem average_of_geometry (g : GeometryInput) :
    packingDensity H ≤ density ∧ ∀ S, Family H S → ∀ c, densityOf S c ≤ density :=
  ⟨(periodic_of_geometry g).global Seven.H_body,
    fun _ hs => (periodic_of_geometry g).all Seven.H_body hs⟩

end
end Pessimal.Averaging.H7
