module

public import Three.Sides

@[expose] public section

/- The piecewise transfer J in the local proposition. Its short branch
   is evaluated by any permitted nearest normal. The long branch compares
   the actual angle at the third center with π/2. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

/-- This version of the offset rule only refers to the sets,
    their centers, and supporting directions with a side. -/
structure Selection (A B : Set ℂ) (g : Bool) (z ε : ℝ) : Prop where
  range : |z| ≤ 1
  phase : ∃ α β : ℝ, SideNormal A α ∧ SideNormal B β ∧ Same (t*z) (α-β)
  side : SideNormal (if g then Pessimal.turn 0 B else A) (direction A B - ε)
  offset : |ε/t - sg g*z/2| ≤ 1/2

variable {A B C : Set ℂ} {g : Bool} {z ε : ℝ}

theorem selection_iff (ha : UnitCopy A) (hb : UnitCopy B) :
    Selection A B g z ε ↔ Admissible A B g z ε := by
  constructor
  · intro h
    obtain ⟨α,β,hα,hβ,hz⟩ := h.phase
    refine ⟨h.range,hz.trans (((side_iff ha).mp hα).sub ((side_iff hb).mp hβ)),?_,h.offset⟩
    cases g
    · exact (side_iff ha).mp h.side
    · exact (side_negative_iff hb).mp h.side
  · intro h
    exact ⟨h.range,⟨_,_,(side_iff ha).mpr (Same.refl _),(side_iff hb).mpr (Same.refl _),h.phase⟩,
      h.side ha hb,h.offset⟩

theorem selection_exists (ha : UnitCopy A) (hb : UnitCopy B) :
    ∃ g z ε, Selection A B g z ε := by
  obtain ⟨g,z,ε,h⟩ := exists_normal A B
  exact ⟨g,z,ε,(selection_iff ha hb).mpr h⟩

theorem Selection.closest (h : Selection A B g z ε) (ha : UnitCopy A) (hb : UnitCopy B)
    {θ : ℝ} (hθ : SideNormal A θ ∨ SideNormal (Pessimal.turn 0 B) θ) :
    |ε| ≤ |direction A B - θ| :=
  ((selection_iff ha hb).mp h).closest ha hb hθ

def shortTransfer (A B : Set ℂ) :=
  pair (length A B) (direction A B - normalAngle A) (direction A B + π - normalAngle B)

def J (A B C : Set ℂ) : ℝ :=
  if length A B < 209/100 then shortTransfer A B
  else if length A B < 29/10 then 0
  else if π/2 < EuclideanGeometry.angle (center A) (center C) (center B) then 1/4 else -1/4

theorem short_formula (ha : UnitCopy A) (hb : UnitCopy B) (h : Selection A B g z ε) :
    shortTransfer A B =
      ShortEdge.C * v * (1-|z|) * (clip (sg g * transverse A B ε / v - z) - z/4) := by
  have he := (selection_iff ha hb).mp h
  rw [shortTransfer,pair,(picked _ _).unique (admissible_iff.mp he) _,transverse_eq]
  rfl

theorem transfer_formula (ha : UnitCopy A) (hb : UnitCopy B) (h : Selection A B g z ε)
    (C : Set ℂ) :
    J A B C =
      if length A B < 209/100 then
        ShortEdge.C * v * (1-|z|) * (clip (sg g * transverse A B ε / v - z) - z/4)
      else if length A B < 29/10 then 0
      else if π/2 < EuclideanGeometry.angle (center A) (center C) (center B) then 1/4 else -1/4 := by
  rw [J,short_formula ha hb h]

variable {ω : Pt → ℝ}

theorem short_eq_flow (hne : point A ≠ point B)
    (ha : Same (normalAngle A) (ω (point A))) (hb : Same (normalAngle B) (ω (point B))) :
    shortTransfer A B = flow ω (point A) (point B) := by
  have hd := direction_same hne
  have h := (picked (direction A B - normalAngle A) (direction A B + π - normalAngle B)).lift
    (hd.sub ha) ((hd.add (Same.refl π)).sub hb)
  rw [shortTransfer,length_eq,flow,pair,pair,phaseA,phaseB]
  exact h.unique (picked _ _) _

theorem J_eq_credit (hne : point A ≠ point B)
    (ha : Same (normalAngle A) (ω (point A))) (hb : Same (normalAngle B) (ω (point B))) :
    J A B C = credit ω (point A) (point B) (point C) := by
  have h : π/2 < EuclideanGeometry.angle (center A) (center C) (center B) ↔
      len (point B) (point C) ^ 2 + len (point C) (point A) ^ 2 < len (point A) (point B) ^ 2 :=
    obtuse _ _ _
  simp only [J,length_eq,short_eq_flow hne ha hb,h,credit,transfer,cut,long,toll,neg_div]
  congr 5

/-- Directed sum when A,B,C are counterclockwise. -/
def cycleSum (A B C : Set ℂ) := J A B C + J B C A + J C A B

/-- The same rule for an arbitrary input order. -/
def transfers (A B C : Set ℂ) :=
  if 0 < twice A B C then cycleSum A B C else cycleSum A C B

end
end Pessimal.Seven.Three
