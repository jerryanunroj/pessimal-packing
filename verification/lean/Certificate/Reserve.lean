module

public import Certificate.Turns

@[expose] public section

/- Why a finite strict certificate leaves room to spare. Each terminal
box tolerates a small increase in its budget. Finiteness makes the
increase uniform. No differentiability of a maximizing chord is used. -/
namespace Pessimal.Cert
noncomputable section
open Finset

variable {oct : Bool} {v : Params} {d : ℕ → ℝ}

namespace WeightedBox

def reserve (u : WeightedBox oct) := (u.value - u.bound*u.peak) / (1+u.peak)

theorem reserve_pos (u : WeightedBox oct) : 0 < u.reserve :=
  div_pos (sub_pos.mpr u.dual) (add_pos_of_pos_of_nonneg one_pos u.peak_spec.1)

/-- The matrix and the weights are fixed while the budget varies. -/
theorem perturbed (u : WeightedBox oct) {r : ℝ} (hr : r ≤ u.reserve) :
    (u.bound + r) * u.peak < u.value := by
  have hp := u.peak_spec.1
  have he : u.reserve * (1+u.peak) = u.value-u.bound*u.peak := by
    rw [reserve,div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg one_pos hp).ne']
  linarith only [mul_le_mul_of_nonneg_right hr hp,u.reserve_pos,he]

theorem cap_reserve (u : WeightedBox oct) {r : ℝ} (hr : r ≤ u.reserve) (h : u.box.Holds v)
    (legal : (scaled v oct d).Legal (nverts oct)) :
    v.spare oct + r < ∑ i ∈ range (nverts oct), d i :=
  (add_le_add_left (u.spare_le h) r).trans_lt (u.lower (u.perturbed hr) h legal)

theorem min_reserve (a : List (WeightedBox oct)) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ a, r ≤ u.reserve := by
  induction a with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons u us ih =>
    obtain ⟨r,hr,h⟩ := ih
    refine ⟨min u.reserve r,lt_min u.reserve_pos hr,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h t ht)

end WeightedBox

def Reserve (r : ℝ) (oct : Bool) : Prop :=
  ∀ {v : Params} {d : ℕ → ℝ}, Feasible oct v → (scaled v oct d).Legal (nverts oct) →
    v.spare oct + r < ∑ i ∈ range (nverts oct), d i

theorem Verified.reserve (h : Verified) (oct : Bool) : ∃ r, 0 < r ∧ Reserve r oct := by
  obtain ⟨a,cover⟩ := h.finite_coverage oct
  obtain ⟨r,hr,hu⟩ := WeightedBox.min_reserve a
  refine ⟨r,hr,?_⟩
  intro v d hv hd
  obtain ⟨u,ha,hb⟩ := cover v hv
  exact u.cap_reserve (hu u ha) hb hd

end
end Pessimal.Cert
