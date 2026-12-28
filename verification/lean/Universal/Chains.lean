module

public import Universal.Rows

@[expose] public section

namespace Pessimal.Rows
noncomputable section

variable {K : Set ℂ} {f : ℕ → ℂ}

def alt12 (i : ℕ) := (12-i)%12
def alt8 (i : ℕ) := 7-i

theorem alt12_internal (i : ℕ) (hi : 0 < i) (hi' : i < 6) : alt12 i ≠ i := by
  unfold alt12
  omega

theorem alt12_cover (j : ℕ) (hj : j < 12) : ∃ i ≤ 6, j = i ∨ j = alt12 i := by
  rcases le_or_gt j 6 with h | h
  · exact ⟨j,h,Or.inl rfl⟩
  · exact ⟨12-j,by omega,Or.inr (by unfold alt12; omega)⟩

theorem alt8_internal (i : ℕ) (_ : 0 < i) (hi : i < 3) : alt8 i ≠ i := by
  unfold alt8
  omega

theorem alt8_cover (j : ℕ) (hj : j < 8) : ∃ i ≤ 3, j = i ∨ j = alt8 i := by
  rcases le_or_gt j 3 with h | h
  · exact ⟨j,h,Or.inl rfl⟩
  · exact ⟨7-j,by omega,Or.inr (by unfold alt8; omega)⟩

theorem Chain.oriented12 (h : Chain K 12 6 f alt12)
    (i : ℕ) (hi : i < 12) (j : ℕ) (hj : j < 12) (h₁ : j ≠ i) (h₂ : j ≠ (i+1)%12) :
    Turn (f i) (f ((i+1)%12)) (f j) := by
  rcases lt_or_ge i 6 with hi' | hi'
  · rw [Nat.mod_eq_of_lt (show i+1 < 12 by omega)] at h₂ ⊢
    exact (h.oriented_side hi' hj).1 h₁ h₂
  · have h₃ : alt12 (11-i+1) = i := by unfold alt12; omega
    have h₄ : alt12 (11-i) = (i+1)%12 := by unfold alt12; omega
    have he := (h.oriented_side (i := 11-i) (by omega) hj).2
    rw [h₃,h₄] at he
    exact he h₁ h₂

theorem Chain.oriented8 (h : Chain K 8 3 f alt8)
    (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) (h₁ : j ≠ i) (h₂ : j ≠ (i+1)%8) :
    Turn (f i) (f ((i+1)%8)) (f j) := by
  rcases lt_trichotomy i 3 with hi' | rfl | hi'
  · rw [Nat.mod_eq_of_lt (show i+1 < 8 by omega)] at h₂ ⊢
    exact (h.oriented_side hi' hj).1 h₁ h₂
  · exact h.oriented_top (by decide) hj h₁ h₂
  by_cases h7 : i = 7
  · subst i
    exact h.oriented_bottom (by decide) hj h₁ h₂
  have h₃ : alt8 (6-i+1) = i := by unfold alt8; omega
  have h₄ : alt8 (6-i) = (i+1)%8 := by unfold alt8; omega
  have he := (h.oriented_side (i := 6-i) (by omega) hj).2
  rw [h₃,h₄] at he
  exact he h₁ h₂

end
end Pessimal.Rows
