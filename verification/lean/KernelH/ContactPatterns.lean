module

public import KernelH.Patterns

@[expose] public section

/- The two columns of the contact table, independently of any
   polynomial certificate or estimate for the transfer. -/
namespace Heptagon.ShortEdge
noncomputable section

/-- The displayed table in the contact-pattern lemma, with false
    denoting minus and true denoting plus. The entries use the
    integer labels and phase sum of the input tuple. -/
def Listed (a b c : Pose) (i j k : ℤ) : Prop :=
  a.g = false ∧ b.g = false ∧
  ((c.g = false ∧
    ((a.z+b.z+c.z = -2 ∧ i=3 ∧ j=3 ∧ k=3) ∨
     (a.z+b.z+c.z =  0 ∧ i=1 ∧ j=3 ∧ k=3) ∨
     (a.z+b.z+c.z =  2 ∧ i=1 ∧ j=1 ∧ k=3))) ∨
   (c.g = true ∧
    ((a.z+b.z+c.z = -2 ∧ ((i=2 ∧ j=4 ∧ k=3) ∨ (i=4 ∧ j=2 ∧ k=3))) ∨
     (a.z+b.z+c.z =  0 ∧ ((i=2 ∧ j=2 ∧ k=3) ∨ (i=2 ∧ j=4 ∧ k=1) ∨ (i=4 ∧ j=2 ∧ k=1))) ∨
     (a.z+b.z+c.z =  2 ∧ i=2 ∧ j=2 ∧ k=1))))

def CyclicList (a b c : Pose) (i j k : ℤ) : Prop :=
  Listed a b c i j k ∨ Listed b c a j k i ∨ Listed c a b k i j

/-- Reflection reverses the traversal and interchanges the signs,
    leaving each phase and its opposite normal angle unchanged. -/
def Nine (a b c : Pose) (i j k : ℤ) : Prop :=
  CyclicList a b c i j k ∨ CyclicList a.flip c.flip b.flip i k j

def SignRule (a : Pose) (i : ℤ) : Prop :=
  (i=1 → a.z < 0) ∧ (i=4 → 0 < a.z)

namespace Pattern

variable {a b c : Pose} {i j k : ℤ}

private theorem all_minus {u v w x y z : ℝ}
    (h : Pattern ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨false,w,z⟩ i j k) :
    CyclicList ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨false,w,z⟩ i j k := by
  obtain ⟨hz,dis⟩ := h.sum_phases
  have lim := h.limits
  have pa := h.h₀.parity
  have pb := h.h₁.parity
  have pc := h.h₂.parity
  simp only [ite_true] at pa pb pc
  have cases' : (i=3 ∧ j=3 ∧ k=3) ∨
      (i=1 ∧ j=3 ∧ k=3) ∨ (i=3 ∧ j=1 ∧ k=3) ∨ (i=3 ∧ j=3 ∧ k=1) ∨
      (i=1 ∧ j=1 ∧ k=3) ∨ (i=1 ∧ j=3 ∧ k=1) ∨ (i=3 ∧ j=1 ∧ k=1) := by omega
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals norm_num [CyclicList,Listed] at hz ⊢
  all_goals first | linarith only [hz] | left; linarith only [hz]

private theorem two_minus {u v w x y z : ℝ}
    (h : Pattern ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨true,w,z⟩ i j k) :
    Listed ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨true,w,z⟩ i j k := by
  obtain ⟨hz,dis⟩ := h.sum_phases
  have lim := h.limits
  have pa := h.h₀.parity
  have pb := h.h₁.parity
  have pc := h.h₂.parity
  simp at pa pb pc
  have bad : ¬(i=4 ∧ j=4 ∧ k=1) := by
    rintro ⟨rfl,rfl,rfl⟩
    have hl := h.h₂.lower
    have hc := h.h₂.phase
    norm_num at hl hc hz
    linarith [abs_le.mp hc]
  have cases' : (i=2 ∧ j=4 ∧ k=3) ∨ (i=4 ∧ j=2 ∧ k=3) ∨
      (i=2 ∧ j=2 ∧ k=3) ∨ (i=2 ∧ j=4 ∧ k=1) ∨ (i=4 ∧ j=2 ∧ k=1) ∨
      (i=2 ∧ j=2 ∧ k=1) := by omega
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals norm_num [Listed] at hz ⊢
  all_goals linarith only [hz]

theorem nine (h : Pattern a b c i j k) : Nine a b c i j k := by
  obtain ⟨x,u,p⟩ := a
  obtain ⟨y,v,q⟩ := b
  obtain ⟨z,w,r⟩ := c
  cases x <;> cases y <;> cases z
  · exact Or.inl (all_minus h)
  · exact Or.inl (Or.inl (two_minus h))
  · exact Or.inl (Or.inr (Or.inr (two_minus h.rot.rot)))
  · exact Or.inr (Or.inr (Or.inl (two_minus h.flip.rot)))
  · exact Or.inl (Or.inr (Or.inl (two_minus h.rot)))
  · exact Or.inr (Or.inl (two_minus h.flip))
  · exact Or.inr (Or.inr (Or.inr (two_minus h.flip.rot.rot)))
  · exact Or.inr (all_minus h.flip)

theorem sign (h : Pattern a b c i j k) (hz : a.z+b.z+c.z = 0) : SignRule a i := by
  constructor
  · rintro rfl
    have hl := h.h₀.lower
    norm_num at hl
    linarith
  · rintro rfl
    have hu := h.h₀.upper
    norm_num at hu
    linarith

theorem signs (h : Pattern a b c i j k) (hz : a.z+b.z+c.z = 0) :
    SignRule a i ∧ SignRule b j ∧ SignRule c k :=
  ⟨h.sign hz,h.rot.sign (by linarith),h.rot.rot.sign (by linarith)⟩

theorem negative_row (h : Pattern a b c i j k) (hz : a.z+b.z+c.z = -2) :
    a.z ≤ 0 ∧ 2 ≤ i := by
  have ha := abs_le.mp h.h₀.phase
  have hb := abs_le.mp h.h₁.phase
  have hc := abs_le.mp h.h₂.phase
  have hi : (1:ℝ) < i := by linarith [h.h₀.lower]
  have hi' : 1 < i := by exact_mod_cast hi
  exact ⟨by linarith,by omega⟩

theorem positive_row (h : Pattern a b c i j k) (hz : a.z+b.z+c.z = 2) :
    0 ≤ a.z ∧ i ≤ 3 := by
  have ha := abs_le.mp h.h₀.phase
  have hb := abs_le.mp h.h₁.phase
  have hc := abs_le.mp h.h₂.phase
  have hi : (i:ℝ) < 4 := by linarith [h.h₀.upper]
  have hi' : i < 4 := by exact_mod_cast hi
  exact ⟨by linarith,by omega⟩

end Pattern
end
end Heptagon.ShortEdge
