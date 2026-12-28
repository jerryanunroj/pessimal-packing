module

public import Heptagon.Heights
public import Heptagon.Packing

@[expose] public section

/- A dart is a counterclockwise lower facet of the lifted points
   with a distinguished first vertex. No abstract triangulation is assumed. -/
namespace Heptagon
noncomputable section
open Finset

structure Dart (P : Finset Pt) (h : Heights) (p q r : Pt) : Prop where
  first : p ∈ P
  second : q ∈ P
  third : r ∈ P
  ccw : 0 < turn p q r
  lower : ∀ s ∈ P, 0 ≤ excess h p q r s

variable {P : Finset Pt} {h : Heights} {p q r s : Pt}

theorem Dart.rot (e : Dart P h p q r) : Dart P h q r p :=
  ⟨e.second,e.third,e.first,by rw [turn_cycle]; exact e.ccw,
    fun s hs => by rw [excess_cycle]; exact e.lower s hs⟩

theorem Dart.distinct (e : Dart P h p q r) : p ≠ q := (turn_ne e.ccw).1

theorem Dart.to_disk (e : Dart P h p q r) (g : Generic P h) : Dart P pointSize p q r :=
  ⟨e.first,e.second,e.third,e.ccw,
    fun s hs => g.preserve p e.first q e.second r e.third s hs (e.lower s hs)⟩

theorem Dart.unique (e : Dart P h p q r) (f : Dart P h p q s) (g : Generic P h) : r = s := by
  by_contra hn
  have ht := g.unique p e.first q e.second r e.third s f.third e.ccw
    f.rot.rot.distinct f.rot.distinct.symm (Ne.symm hn)
  apply ht
  linarith [e.lower s f.third, f.lower r e.third, excess_flip h p q r s]

def step (p : Pt) (a b : ℝ) (z : Pt) : ℝ := a*(z.x-p.x)+b*(z.y-p.y)
def slack (h : Heights) (p : Pt) (a b : ℝ) (z : Pt) := h z-h p-step p a b z
def Supports (P : Finset Pt) (h : Heights) (p : Pt) (a b : ℝ) : Prop :=
  ∀ z ∈ P, 0 ≤ slack h p a b z

variable {a b : ℝ}
theorem Dart.support (e : Dart P h p q r) :
    ∃ a b, Supports P h p a b ∧ slack h p a b q = 0 ∧ slack h p a b r = 0 := by
  let A := ((h q-h p)*(r.y-p.y)-(h r-h p)*(q.y-p.y))/turn p q r
  let B := ((h r-h p)*(q.x-p.x)-(h q-h p)*(r.x-p.x))/turn p q r
  have hh := e.ccw
  have eq (z : Pt) : slack h p A B z = excess h p q r z / turn p q r := by
    unfold slack step excess A B
    field_simp
    unfold turn
    ring
  refine ⟨A,B,fun z hz => ?_,?_,?_⟩
  · rw [eq]
    exact div_nonneg (e.lower z hz) hh.le
  · rw [eq]
    simp [excess]
  · rw [eq]
    simp [excess]

theorem Supports.dart (L : Supports P h p a b)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (ht : 0 < turn p q r)
    (eq : slack h p a b q = 0) (er : slack h p a b r = 0) : Dart P h p q r := by
  refine ⟨hp,hq,hr,ht,?_⟩
  intro z hz
  have he : excess h p q r z = turn p q r*slack h p a b z -
      turn p z r*slack h p a b q - turn p q z*slack h p a b r := by
    unfold excess slack turn step
    ring
  rw [he,eq,er,mul_zero,mul_zero,sub_zero,sub_zero]
  exact mul_nonneg ht.le (L z hz)

theorem Supports.reverse (L : Supports P h p a b) (eq : slack h p a b q = 0) :
    Supports P h q a b ∧ slack h q a b p = 0 := by
  constructor
  · intro z hz
    have f := L z hz
    unfold slack step at *
    linarith
  · unfold slack step at *
    linarith

theorem slack_point (C p q : Pt) :
    slack pointSize p (2*C.x) (2*C.y) q = d2 C q - d2 C p := by
  unfold slack step pointSize d2
  ring

theorem Generic.starts (g : Generic P h) {ω : Pt → ℝ} (pack : Packed ω P)
    (hp : p ∈ P) : Supports P h p (2*p.x) (2*p.y) := by
  intro z hz
  by_cases ep : p = z
  · simp [← ep,slack,step]
  have gp := abs_lt.mp (g.near p hp)
  have gz := abs_lt.mp (g.near z hz)
  have sep := pack.spacing2 hp hz ep
  have eq := slack_point p p z
  rw [d2_self] at eq
  unfold slack at *
  linarith

/-- Tilt a lower supporting plane to its first new contact. -/
theorem Supports.tilt (L : Supports P h p a b) {v w : ℝ}
    (pos : ∃ r ∈ P, 0 < step p v w r) :
    ∃ A B r, r ∈ P ∧ 0 < step p v w r ∧ Supports P h p A B ∧
      slack h p A B r = 0 ∧
      ∀ q, slack h p a b q = 0 → step p v w q = 0 → slack h p A B q = 0 := by
  let Q := P.filter (fun z => 0 < step p v w z)
  have ne : Q.Nonempty := by
    obtain ⟨r,hr,he⟩ := pos
    exact ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
  obtain ⟨r,hr,minim⟩ := exists_min_image Q
    (fun z => slack h p a b z/step p v w z) ne
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  let t := slack h p a b r / step p v w r
  have tn : 0 ≤ t := div_nonneg (L r h1) h2.le
  have identity (z : Pt) :
      slack h p (a+t*v) (b+t*w) z = slack h p a b z - t*step p v w z := by
    unfold slack step
    ring
  refine ⟨a+t*v,b+t*w,r,h1,h2,?_,?_,?_⟩
  · intro z hz
    rw [identity]
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (step p v w z) with he|he
    · exact (le_div_iff₀ he).mp (minim z (mem_filter.mpr ⟨hz,he⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos tn he).trans (L z hz)
  · rw [identity, show t*step p v w r = slack h p a b r from div_mul_cancel₀ _ h2.ne',sub_self]
  · intro q eq ez
    rw [identity,eq,ez,mul_zero,sub_zero]

theorem Supports.face (L : Supports P h p a b)
    (hp : p ∈ P) (hq : q ∈ P) (eq : slack h p a b q = 0)
    (left : ∃ z ∈ P, 0 < turn p q z) : ∃ r, Dart P h p q r := by
  have iden (z : Pt) : step p (p.y-q.y) (q.x-p.x) z = turn p q z := by
    unfold step turn
    ring
  obtain ⟨z,hz,ht⟩ := left
  obtain ⟨A,B,r,hr,he,F,er,keep⟩ := L.tilt ⟨z,hz,(iden z).symm ▸ ht⟩
  rw [iden] at he
  exact ⟨r,F.dart hp hq hr he (keep q eq (by rw [iden,turn_122])) er⟩

theorem Dart.reverse (e : Dart P h p q r) (right : ∃ z ∈ P, 0 < turn q p z) :
    ∃ s, Dart P h q p s := by
  obtain ⟨a,b,L,eq,_⟩ := e.support
  obtain ⟨M,ep⟩ := L.reverse eq
  exact M.face e.second e.first ep right

theorem Generic.star (g : Generic P h) {ω : Pt → ℝ} (pack : Packed ω P)
    (hp : p ∈ P) (ne : ∃ z ∈ P, p ≠ z)
    (inside : ∀ q ∈ P, p ≠ q → ∃ z ∈ P, 0 < turn p q z) : ∃ q r, Dart P h p q r := by
  obtain ⟨z,hz,hn⟩ := ne
  have pos : 0 < step p (z.x-p.x) (z.y-p.y) z := by
    simpa only [d2,step,sq] using d2_pos hn
  obtain ⟨A,B,q,hq,he,F,eq,_⟩ := (g.starts pack hp).tilt ⟨z,hz,pos⟩
  have hne : p ≠ q := by rintro rfl; simp [step] at he
  exact ⟨q,F.face hp hq eq (inside q hq hne)⟩

end
end Heptagon
