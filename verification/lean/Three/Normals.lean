module

public import Three.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/- Express the angular choices in the paper's normal coordinates.
   The closed offset interval keeps all allowed ties. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

def edge (A B : Set ℂ) : ℂ := center B - center A
def direction (A B : Set ℂ) : ℝ := (edge A B).arg
def length (A B : Set ℂ) : ℝ := dist (center A) (center B)
def normal (A B : Set ℂ) (ε : ℝ) : ℂ := unit (direction A B - ε)
def transverse (A B : Set ℂ) (ε : ℝ) : ℝ := Pessimal.det (normal A B ε) (edge A B)

/-- g = true means the normal belongs to the negative second copy.
    ε is the signed angle from the selected normal to the directed edge. -/
structure Admissible (A B : Set ℂ) (g : Bool) (z ε : ℝ) : Prop where
  range : |z| ≤ 1
  phase : Same (t*z) (normalAngle A - normalAngle B)
  source : Same (direction A B - ε) (if g then normalAngle B + π else normalAngle A)
  offset : |ε/t - sg g*z/2| ≤ 1/2

variable {A B : Set ℂ} {g : Bool} {z ε : ℝ}

theorem length_eq (A B : Set ℂ) : length A B = len (point A) (point B) :=
  distance _ _

theorem transverse_eq (A B : Set ℂ) (ε : ℝ) :
    transverse A B ε = length A B * sin ε := by
  have hu : sin ε = sin (direction A B) * cos (direction A B - ε)
      - cos (direction A B) * sin (direction A B - ε) := by
    rw [← sin_sub,sub_sub_cancel]
  have hl : length A B = ‖edge A B‖ := by rw [length,edge,dist_comm,dist_eq_norm]
  rw [transverse,Pessimal.det,normal,hl,hu,mul_sub,← mul_assoc,← mul_assoc]
  unfold direction
  rw [Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg]
  simp only [unit]
  ring

theorem admissible_iff : Admissible A B g z ε ↔
    Picked (direction A B - normalAngle A) (direction A B + π - normalAngle B) ⟨g,z,ε⟩ := by
  let d := direction A B
  let a := normalAngle A
  let b := normalAngle B
  have hp : Same (t*z) (a-b) ↔ Same (t*(1+z)) (d+π-b-(d-a)) := by
    constructor
    · rintro ⟨k,h⟩; exact ⟨k-3,by push_cast; linarith [t_seven]⟩
    · rintro ⟨k,h⟩; exact ⟨k+3,by push_cast; linarith [t_seven]⟩
  have hn : Same (d-ε) (if g then b+π else a) ↔ Same ε (if g then d+π-b else d-a) := by
    cases g
    · simp only [Bool.false_eq_true,ite_false]
      constructor <;> rintro ⟨k,h⟩ <;> exact ⟨-k,by push_cast; linarith⟩
    · simp only [ite_true]
      constructor <;> rintro ⟨k,h⟩ <;> exact ⟨-k-7,by push_cast; linarith [t_seven]⟩
  have ho : |ε/t - sg g*z/2| ≤ 1/2 ↔ ε ∈ Icc (lo g z) (hi g z) := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ t_pos,div_le_iff₀ t_pos,mem_Icc]
    unfold lo hi
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  exact ⟨fun h => ⟨h.range,hp.mp h.phase,hn.mp h.source,ho.mp h.offset⟩,
    fun h => ⟨h.unit,hp.mpr h.phase,hn.mpr h.normal,ho.mpr h.offset⟩⟩

theorem exists_normal (A B : Set ℂ) : ∃ g z ε, Admissible A B g z ε := by
  obtain ⟨⟨g,z,ε⟩,h⟩ := pick_exists (direction A B - normalAngle A)
    (direction A B + π - normalAngle B)
  exact ⟨g,z,ε,admissible_iff.mpr h⟩

private theorem nearest_bound {w : ℝ} (hu : |z| ≤ 1)
    (he : ε ∈ Icc (lo g z) (hi g z))
    (hw : Same w ε ∨ Same w (ε-2*hi g z)) : |ε| ≤ |w| := by
  obtain ⟨hl,hn,hp,hh⟩ := cone_size g hu
  obtain ⟨h₁,h₂⟩ := he
  have h₃ := ShortEdge.width g z
  have left (h : w ≤ ε - 2*hi g z) : |ε| ≤ |w| := by
    apply le_trans _ (neg_le_abs w)
    rw [abs_le]
    constructor <;> linarith
  have right (h : ε - 2*lo g z ≤ w) : |ε| ≤ |w| := by
    apply le_trans _ (le_abs_self w)
    rw [abs_le]
    constructor <;> linarith
  rcases hw with ⟨k,hk⟩|⟨k,hk⟩
  · rcases lt_trichotomy k 0 with h|h|h
    · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact left (by linarith [mul_le_mul_of_nonneg_right h t_pos.le])
    · simp [h] at hk
      exact hk.symm ▸ le_rfl
    · have h : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact right (by linarith [mul_le_mul_of_nonneg_right h t_pos.le])
  · rcases le_or_gt k 0 with h|h
    · have h : (k:ℝ) ≤ 0 := by exact_mod_cast h
      exact left (by linarith [mul_le_mul_of_nonneg_right h t_pos.le])
    · have h : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact right (by linarith [mul_le_mul_of_nonneg_right h t_pos.le])

/-- Among all lifts of all normals in the two lists, the chosen one
    has the smallest angular separation from the directed edge. -/
theorem Admissible.nearest (h : Admissible A B g z ε) {φ : ℝ}
    (hφ : Same φ (normalAngle A) ∨ Same φ (normalAngle B + π)) :
    |ε| ≤ |direction A B - φ| := by
  have he := admissible_iff.mp h
  apply nearest_bound h.range he.offset
  have hw : Same (direction A B - φ) (direction A B - normalAngle A) ∨
      Same (direction A B - φ) (direction A B + π - normalAngle B) := by
    rcases hφ with hφ|⟨j,hj⟩
    · exact Or.inl ((Same.refl _).sub hφ)
    · exact Or.inr ⟨-j-7,by push_cast; linarith [t_seven]⟩
  obtain ⟨k,hk⟩ := he.phase
  have hn := he.normal
  cases g
  · simp only [Bool.false_eq_true,ite_false] at hn
    rcases hw with hw|hw
    · exact Or.inl (hw.trans hn.symm)
    · right
      apply hw.trans
      obtain ⟨j,hj⟩ := hn
      exact ⟨1-k-j,by unfold hi sg; simp only [Bool.false_eq_true,ite_false]; push_cast; linarith⟩
  · simp only [ite_true] at hn
    rcases hw with hw|hw
    · right
      apply hw.trans
      obtain ⟨j,hj⟩ := hn
      exact ⟨k-j,by unfold hi sg; simp only [ite_true]; push_cast; linarith⟩
    · exact Or.inl (hw.trans hn.symm)

theorem direction_same (h : point A ≠ point B) :
    Same (direction A B) (Heptagon.arg (point A) (point B)) := by
  have hn := (len_pos h).ne'
  have hl : len (point A) (point B) = ‖edge A B‖ := by
    rw [← length_eq,length,edge,dist_comm,dist_eq_norm]
  obtain ⟨hx,hy⟩ := arg_eq h
  have hc : cos (direction A B) = cos (Heptagon.arg (point A) (point B)) := by
    apply mul_left_cancel₀ hn
    rw [← hx,hl,direction,Complex.norm_mul_cos_arg]
    rfl
  have hs : sin (direction A B) = sin (Heptagon.arg (point A) (point B)) := by
    apply mul_left_cancel₀ hn
    rw [← hy,hl,direction,Complex.norm_mul_sin_arg]
    rfl
  have e : cos (direction A B - Heptagon.arg (point A) (point B)) = 1 := by
    rw [cos_sub,hc,hs]
    linarith [sin_sq_add_cos_sq (Heptagon.arg (point A) (point B))]
  obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp e
  exact ⟨7*k,by push_cast; linarith [congrArg (fun r : ℝ => (k:ℝ)*r) t_seven]⟩

end
end Pessimal.Seven.Three
