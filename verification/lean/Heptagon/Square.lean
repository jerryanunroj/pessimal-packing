module

public import Heptagon.Balance

@[expose] public section

namespace Heptagon
noncomputable section
open Finset

theorem critical_pos : 0 < critical := by linarith [critical_bounds.1]
theorem polygon_area_pos : 0 < 7*u*v := by
  have hu := u_pos
  have hv := v_pos
  positivity

theorem density_pos : 0 < density := by
  rw [← density_eq]
  exact div_pos polygon_area_pos (mul_pos (by norm_num) critical_pos)

theorem density_mul : density*(2*critical) = 7*u*v := by
  rw [← density_eq, div_mul_cancel₀ _ (by linarith [critical_pos])]

theorem square_bound {P : Finset Pt} {ω : Pt → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (pack : Packed ω P) (box : ∀ p ∈ P, InSquare R p) :
    (P.card:ℝ)*(7*u*v) ≤ 4*(R+4)^2*density := by
  let n := ⌈R⌉₊+2
  have hi : R+2 ≤ n := by unfold n; push_cast; linarith [Nat.le_ceil R]
  have lo : (n:ℝ) ≤ R+3 := by unfold n; push_cast; linarith [Nat.ceil_lt_add_one hr]
  obtain ⟨Q,sub,F⟩ := enlarge pack box hi
  obtain ⟨h,g⟩ := generic_exists Q
  have inside (p : Pt) (hp : p ∈ P) : InsideSquare n p :=
    ⟨by linarith [(box p hp).1],by linarith [(box p hp).2]⟩
  have num : 6*(P.card:ℝ) ≤ (flags Q h).card := by
    exact_mod_cast F.count_flags g sub inside
  have sum := cost_bound F g
  have top : ((n:ℝ)+1)*((n:ℝ)+toll) ≤ (R+4)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by unfold toll; linarith) (by unfold toll; positivity)
      (by positivity)
  have bound : (P.card:ℝ)*(2*critical) ≤ 4*(R+4)^2 := by
    linarith [mul_le_mul_of_nonneg_right num critical_pos.le]
  rw [← density_mul,mul_comm density,mul_assoc _ _ density |>.symm]
  exact mul_le_mul_of_nonneg_right bound density_pos.le

def shift (C p : Pt) : Pt := ⟨p.x-C.x,p.y-C.y⟩
def move (C p : Pt) : Pt := ⟨p.x+C.x,p.y+C.y⟩

@[simp] theorem move_shift (C p : Pt) : move C (shift C p) = p := by simp [move,shift]
@[simp] theorem shift_move (C p : Pt) : shift C (move C p) = p := by simp [move,shift]

theorem shift_injective (C : Pt) : Function.Injective (shift C) :=
  Function.LeftInverse.injective (move_shift C)

theorem interior_shift (C p z : Pt) (w : ℝ) :
    interiorAt w (shift C p) z ↔ interiorAt w p (move C z) := by
  dsimp only [interiorAt,shift,move]
  rw [show z.x-(p.x-C.x) = z.x+C.x-p.x by ring,
      show z.y-(p.y-C.y) = z.y+C.y-p.y by ring]

theorem Packed.shifted {P : Finset Pt} {ω : Pt → ℝ} (pack : Packed ω P) (C : Pt) :
    Packed (fun z => ω (move C z)) (P.image (shift C)) := by
  intro p hp q hq ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  intro z h1 h2
  simp only [move_shift,interior_shift] at h1 h2
  exact pack u hu w hw (fun h => ne (congrArg _ h)) _ h1 h2

theorem square_upper {P : Finset Pt} {ω : Pt → ℝ} {R : ℝ} {C : Pt}
    (hr : 0 ≤ R) (pack : Packed ω P) (box : ∀ p ∈ P, InSquare R (shift C p)) :
    (P.card:ℝ)*(7*u*v) ≤ 4*(R+4)^2*density := by
  rw [← card_image_of_injective P (shift_injective C)]
  apply square_bound hr (pack.shifted C)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact box p hp

end
end Heptagon
