module

public import PeriodicMesh.Selected

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

open Heptagon.ShortEdge (Profile)

theorem Model.profile (h : Model A p q r) : Profile A.mark p q r := by
  rcases h with h|h|h|h|h|h
  · exact h.profile
  · exact h.profile.swap
  · exact h.profile.rot.rot
  · exact h.profile.swap.rot.rot
  · exact h.profile.rot
  · exact h.profile.swap.rot

theorem Model.credit_zero (h : Model A p q r) : credit A.mark p q r = 0 :=
  h.profile.a.credit_zero _

/-- Every other center sees a sufficiently short edge at a strictly
acute angle. In particular two opposite angles across such an edge
cannot be supplementary. -/
theorem acute_at (hp : p ∈ A.centers) (hq : q ∈ A.centers) (hs : s ∈ A.centers)
    (h₁ : s ≠ p) (h₂ : s ≠ q) (hL : len p q < cut) :
    0 < d2 p s + d2 s q - d2 p q := by
  have hp' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5)
    (m_lo.trans (spacing hp hs h₁.symm)) 2
  have hq' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5)
    (m_lo.trans (spacing hs hq h₂)) 2
  have hL' := pow_le_pow_left₀ (len_nonneg p q) hL.le 2
  rw [len_sq] at hp' hq' hL'
  unfold cut at hL'
  linarith only [hp',hq',hL']

theorem edge_excess (p q r s : Pt) :
    2 * excess pointSize p q r s =
      Heptagon.turn p q r * (d2 p s + d2 s q - d2 p q) +
      Heptagon.turn q p s * (d2 q r + d2 r p - d2 p q) := by
  unfold excess Heptagon.turn pointSize d2
  ring

private theorem same_side (h : Face A p q r) (g : Profile A.mark p q r)
    (hs : s ∈ A.centers) (h₁ : s ≠ p) (h₂ : s ≠ q)
    (he : excess pointSize p q r s = 0) : 0 < Heptagon.turn p q s := by
  obtain ⟨_,hqr,hrp⟩ := turn_ne h.direct
  have ha := acute_at h.first h.second hs h₁ h₂ g.a.2.1
  have hb := acute_at h.first h.second h.third hrp hqr.symm g.a.2.1
  rw [d2_symm p r,d2_symm r q,add_comm] at hb
  have he' := edge_excess p q r s
  rw [he,turn_rev p q s] at he'
  apply pos_of_mul_pos_left _ hb.le
  linarith only [he',mul_pos h.direct ha]

/-- A model triangle cannot have a fourth center on its empty circle.
A tie would put the center strictly on the inside of all three oriented
edges, contradicting the supporting plane of the squared norm. -/
theorem Model.no_tie (g : Model A p q r) (h : Face A p q r) (hs : s ∈ A.centers)
    (he : excess pointSize p q r s = 0) : s = p ∨ s = q ∨ s = r := by
  by_contra! hne
  have hp := same_side h g.profile hs hne.1 hne.2.1 he
  have hq := same_side h.rotate g.profile.rot hs hne.2.1 hne.2.2
    (by rw [excess_cycle]; exact he)
  have hr := same_side h.rotate.rotate g.profile.rot.rot hs hne.2.2 hne.1
    (by rw [excess_cycle,excess_cycle]; exact he)
  have he' : excess pointSize p q r s =
      -(Heptagon.turn q r s * d2 s p + Heptagon.turn r p s * d2 s q +
        Heptagon.turn p q s * d2 s r) := by
    rw [disk_excess s,d2_self]
    unfold Heptagon.turn
    ring
  linarith only [he,he',mul_pos hp (d2_pos hne.2.2),mul_pos hq (d2_pos hne.1),
    mul_pos hr (d2_pos hne.2.1)]

theorem Model.selected (g : Model A p q r) (h : Face A p q r) (T : Triangulation A a b) :
    T.Selected p q r := by
  refine ⟨h,?_⟩
  intro s hs he
  rcases g.no_tie h hs he with rfl|rfl|rfl <;> simp [excess]

end
end Pessimal.Averaging.H7
