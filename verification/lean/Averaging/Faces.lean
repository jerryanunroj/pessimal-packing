module

public import Averaging.Centers
public import Heptagon.Local
public import Heptagon.Disks

@[expose] public section

/- Local inequalities on actual counterclockwise triples. The empty disk
may contain any number of further centers on its boundary. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies)
open Heptagon.ShortEdge (Marked)

variable {A : PlanePacking} {p q r s : Pt}

structure Face (A : PlanePacking) (p q r : Pt) : Prop where
  first : p ∈ A.centers
  second : q ∈ A.centers
  third : r ∈ A.centers
  direct : 0 < Heptagon.turn p q r
  circle : ∃ C, d2 C p = d2 C q ∧ d2 C p = d2 C r ∧
    ∀ z ∈ A.centers, d2 C p ≤ d2 C z

theorem Face.rotate (h : Face A p q r) : Face A q r p := by
  obtain ⟨C,he,hf,hs⟩ := h.circle
  exact ⟨h.second,h.third,h.first,ccw h.direct,C,he.symm.trans hf,he.symm,
    fun _ hz => he.symm.trans_le (hs _ hz)⟩

theorem Face.radius (h : Face A p q r) (hSat : Saturated H (copies A)) :
    len p q * len q r * len r p ≤ 4 * Heptagon.turn p q r := by
  obtain ⟨C,he,hf,hs⟩ := h.circle
  obtain ⟨z,hz,hz'⟩ := covering hSat C
  have hr := (hs z hz).trans hz'.le
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (len_nonneg _ _) (len_nonneg _ _)) (len_nonneg _ _))
    (mul_nonneg (by norm_num) h.direct.le)).mp
  rw [circum_identity he hf]
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (Heptagon.turn p q r))]

def Model (A : PlanePacking) (p q r : Pt) : Prop :=
  Marked A.mark p q r ∨ Marked A.mark q p r ∨ Marked A.mark q r p ∨
    Marked A.mark r q p ∨ Marked A.mark r p q ∨ Marked A.mark p r q

def score (A : PlanePacking) (p q r : Pt) : ℝ :=
  Heptagon.turn p q r / 2 + credit A.mark p q r + credit A.mark q r p + credit A.mark r p q

/-- The local face inequality and its equality classification, now
requiring only the empty circumdisk and saturation of the packing. -/
theorem Face.local_bound (h : Face A p q r) (hSat : Saturated H (copies A)) :
    critical ≤ score A p q r ∧ (score A p q r = critical ↔ Model A p q r) := by
  obtain ⟨hp,hq,hr⟩ := turn_ne h.direct
  exact local_area_bound h.direct (A.clear _ h.first _ h.second hp)
    (A.clear _ h.second _ h.third hq) (A.clear _ h.third _ h.first hr) (h.radius hSat)

theorem Face.excess_nonneg (h : Face A p q r) (hs : s ∈ A.centers) :
    0 ≤ excess pointSize p q r s := by
  obtain ⟨C,he,hf,hm⟩ := h.circle
  let P : Finset Pt := {p,q,r,s}
  have hi : Supports P pointSize p (2*C.x) (2*C.y) := by
    intro z hz
    rw [slack_point]
    apply sub_nonneg.mpr
    apply hm
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h.first
    · exact h.second
    · exact h.third
    · exact hs
  have hd := hi.dart (by simp [P]) (q := q) (r := r) (by simp [P]) (by simp [P])
    h.direct (by rw [slack_point,he,sub_self]) (by rw [slack_point,hf,sub_self])
  exact hd.lower s (by simp [P])

/-- If s is on the other side of pq, emptiness of the first circumdisk
rules out two strictly obtuse opposite angles. No tie-breaking or
generality assumption enters this argument. -/
theorem Face.cancellation (h : Face A p q r) (hs : s ∈ A.centers)
    (hw : 0 < Heptagon.turn q p s) :
    credit A.mark p q r + credit A.mark q p s ≤ 0 := by
  unfold credit
  rw [len_symm q p,flow_reverse A.mark (turn_ne h.direct).1]
  apply pair_sum (add_neg_cancel _)
  simp only [len_sq]
  rintro ⟨ha,hb⟩
  have he : 2 * excess pointSize p q r s =
      Heptagon.turn p q r * (d2 p s + d2 s q - d2 p q) +
      Heptagon.turn q p s * (d2 q r + d2 r p - d2 p q) := by
    unfold excess pointSize Heptagon.turn d2
    ring
  have hm := h.excess_nonneg hs
  linarith only [he,hm,mul_neg_of_pos_of_neg h.direct (sub_neg.mpr hb),
    mul_neg_of_pos_of_neg hw (sub_neg.mpr ha)]

end
end Pessimal.Averaging.H7
