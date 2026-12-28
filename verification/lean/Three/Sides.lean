module

public import Three.Normals

@[expose] public section

/- A supporting direction is a side normal precisely when the maximum
   projection is achieved at two different points. This recovers the
   two lists of normals directly from the filled sets. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Real Set

def proj (θ : ℝ) (x : ℂ) : ℝ := cos θ * x.re + sin θ * x.im
def Supports (A : Set ℂ) (θ : ℝ) (x : ℂ) : Prop := ∀ y ∈ A, proj θ y ≤ proj θ x
def SideNormal (A : Set ℂ) (θ : ℝ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ Supports A θ x ∧ Supports A θ y

variable {A B : Set ℂ} {α β θ : ℝ} {x y : ℂ} {p : Pt}

private theorem axis_zero (α : ℝ) (p : Pt) (x : ℂ) :
    (axes α p 0 x).1 = proj α x - proj α p.asC := by
  simp [axes,proj,Pt.asC]
  ring

private theorem vertices_support (α : ℝ) (p : Pt) :
    Supports (closedCopy α p) α (vertex α p 0) ∧
    Supports (closedCopy α p) α (vertex α p 1) := by
  have lo : axes α p 0 (vertex α p 0) = (u,v) := by simp [axes_vertex,u,v]
  have hi : axes α p 0 (vertex α p 1) = (u,-v) := by
    rw [axes_vertex,show t+(((0:ℤ)-1:ℤ):ℝ)*(2*t) = -t by push_cast; ring,cos_neg,sin_neg]
    rfl
  constructor <;> intro y hy <;> have h := hy 0 <;> rw [axis_zero] at h
  · have e := congrArg Prod.fst lo
    rw [axis_zero] at e
    dsimp only at e
    linarith only [h,e]
  · have e := congrArg Prod.fst hi
    rw [axis_zero] at e
    dsimp only at e
    linarith only [h,e]

private theorem side_at_zero (α : ℝ) (p : Pt) : SideNormal (closedCopy α p) α := by
  refine ⟨_,vertices_subset α p (vertex_in _ _ 0),_,vertices_subset α p (vertex_in _ _ 1),
    ?_,vertices_support α p⟩
  intro he
  have eq := congrArg (fun z => (axes α p 0 z).2) he
  simp only [axes_vertex,sub_self,Int.cast_zero,zero_mul,add_zero] at eq
  rw [show t+(((0:ℤ)-1:ℤ):ℝ)*(2*t) = -t by push_cast; ring,sin_neg] at eq
  linarith [show 0 < sin t from v_pos]

private theorem between (α β θ : ℝ) (x : ℂ) :
    sin (β-α) * proj θ x =
      sin (β-θ)*proj α x + sin (θ-α)*proj β x := by
  simp only [proj,sin_sub]
  ring

private theorem two_directions (h : 0 < sin (β-α)) (ha : proj α x = proj α y)
    (hb : proj β x = proj β y) : x = y := by
  have e (φ : ℝ) : proj φ x = proj φ y := by
    apply mul_left_cancel₀ h.ne'
    rw [between α β φ x,between α β φ y,ha,hb]
  exact Complex.ext (by simpa [proj] using e 0) (by simpa [proj] using e (π/2))

private theorem unique_between (hl : α < θ) (hh : θ < β) (hw : β-α < π)
    (h₁ : Supports A α x) (h₂ : Supports A β x)
    (hx : x ∈ A) (hy : y ∈ A) (h₃ : Supports A θ y) : x = y := by
  have h : 0 < sin (β-α) := sin_pos_of_pos_of_lt_pi (by linarith) hw
  have hl' : 0 < sin (θ-α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hh' : 0 < sin (β-θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have he := mul_le_mul_of_nonneg_left (h₃ _ hx) h.le
  rw [between α β θ x,between α β θ y] at he
  apply two_directions h
  · apply le_antisymm _ (h₁ _ hy)
    apply le_of_mul_le_mul_left _ hh'
    linarith only [he,mul_le_mul_of_nonneg_left (h₂ _ hy) hl'.le]
  · apply le_antisymm _ (h₂ _ hy)
    apply le_of_mul_le_mul_left _ hl'
    linarith only [he,mul_le_mul_of_nonneg_left (h₁ _ hy) hh'.le]

private theorem between_not_side (hl : α < θ) (hh : θ < α+2*t) :
    ¬ SideNormal (closedCopy α p) θ := by
  have he : vertex α p 0 = vertex (α+2*t) p 1 := by
    simp [vertex]
    ring_nf
  have e : closedCopy α p = closedCopy (α+2*t) p := same_copy ⟨-1,by push_cast; ring⟩ p
  have h₁ := (vertices_support α p).1
  have h₂ : Supports (closedCopy α p) (α+2*t) (vertex α p 0) := by
    rw [e,he]; exact (vertices_support _ _).2
  have hu := vertices_subset α p (vertex_in α p 0)
  have h : α+2*t-α < π := by linarith [t_seven,t_pos]
  rintro ⟨x,hx,y,hy,hne,h₃,h₄⟩
  exact hne ((unique_between hl hh h h₁ h₂ hu hx h₃).symm.trans
    (unique_between hl hh h h₁ h₂ hu hy h₄))

theorem side_iff (ha : UnitCopy A) : SideNormal A θ ↔ Same θ (normalAngle A) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := reduce_angle (θ-normalAngle A) t_pos
    obtain ⟨h₁,h₂⟩ := abs_le.mp hk
    by_contra hn
    obtain ⟨a,he,hl,hh⟩ : ∃ a, Same a (normalAngle A) ∧ a < θ ∧ θ < a+2*t := by
      have ne (j : ℤ) : θ ≠ normalAngle A + j*(2*t) := fun e => hn ⟨j,e⟩
      rcases le_total 0 (θ-normalAngle A+k*(2*t)) with hp|hp
      · refine ⟨_,Same.shift _ (-k),lt_of_le_of_ne ?_ (ne _).symm,?_⟩ <;>
          push_cast <;> linarith [t_pos]
      · refine ⟨_,Same.shift _ (-k-1),?_,lt_of_le_of_ne ?_ ?_⟩
        · push_cast; linarith [t_pos]
        · push_cast; linarith
        · intro e
          apply ne (-k)
          rw [e]
          push_cast
          ring
    have hi := ha.place.trans (same_copy he.symm _)
    rw [hi] at h
    exact between_not_side hl hh h
  · intro h
    have e := ha.place.trans (same_copy h.symm _)
    rw [e]
    exact side_at_zero θ _

theorem side_negative : SideNormal (Pessimal.turn 0 A) θ ↔ SideNormal A (θ-π) := by
  have hp (x : ℂ) : proj θ (0-x) = proj (θ-π) x := by simp [proj]
  have he (x : ℂ) : Supports (Pessimal.turn 0 A) θ (0-x) ↔ Supports A (θ-π) x := by
    constructor
    · intro h y hy
      rw [← hp,← hp]
      exact h _ ⟨_,hy,rfl⟩
    · rintro h _ ⟨y,hy,rfl⟩
      change proj θ (0-y) ≤ proj θ (0-x)
      rw [hp,hp]
      exact h _ hy
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hne,h₁,h₂⟩
    exact ⟨x,hx,y,hy,fun e => hne (by rw [e]),(he x).mp h₁,(he y).mp h₂⟩
  · rintro ⟨x,hx,y,hy,hne,h₁,h₂⟩
    exact ⟨0-x,⟨x,hx,rfl⟩,0-y,⟨y,hy,rfl⟩,fun h => hne (by simpa using h),
      (he x).mpr h₁,(he y).mpr h₂⟩

theorem side_negative_iff (ha : UnitCopy A) :
    SideNormal (Pessimal.turn 0 A) θ ↔ Same θ (normalAngle A + π) := by
  rw [side_negative,side_iff ha]
  constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨k,by linarith⟩

variable {g : Bool} {z ε : ℝ}

theorem Admissible.side (h : Admissible A B g z ε) (ha : UnitCopy A) (hb : UnitCopy B) :
    SideNormal (if g then Pessimal.turn 0 B else A) (direction A B - ε) := by
  have hn := h.source
  cases g
  · exact (side_iff ha).mpr hn
  · exact (side_negative_iff hb).mpr hn

theorem Admissible.closest (h : Admissible A B g z ε) (ha : UnitCopy A) (hb : UnitCopy B)
    (hθ : SideNormal A θ ∨ SideNormal (Pessimal.turn 0 B) θ) :
    |ε| ≤ |direction A B - θ| :=
  h.nearest (hθ.imp (side_iff ha).mp (side_negative_iff hb).mp)

end
end Pessimal.Seven.Three
