module

public import Near.Rays

@[expose] public section

namespace Pessimal.Near
noncomputable section
open Set Filter Topology

/-- Test half of the vector from a point of the opposite side to vertex i. -/
def trial (M : Shape) (i : Fin 7) (t : ℝ) : ℂ :=
  (1/2:ℝ) • (M i - ray M (i+3) t)

/-- A diameter and two parallel half-length chords of a bad body. -/
structure Sample (K : Set ℂ) (M : Shape) (ρ : ℝ) (i : Fin 7) (t l : ℝ)
    (k p r : ℂ) : Prop where
  length : 1 ≤ l
  whole : Seg K ((2*l) • trial M i t) k
  top : Seg K (l • trial M i t) p
  bottom : Seg K (l • trial M i t) r
  bound : twice M ≤ 4*ρ*det (l • trial M i t) (p-r)

def Rigid (m : Shape) (ρ b : ℝ) (i : Fin 7) : Prop :=
  ∀ l k p r, Sample (convexHull ℝ (range m)) m ρ i (1/2) l k p r →
    l = 1 ∧ k = ray m (i+3) (1/2) ∧ p = ray m (i+2) b ∧ r = ray m (i+4) (1-b)

structure Nearby (m : Shape) (ρ : ℝ) (M : ℕ → Shape) (K : ℕ → Set ℂ) : Prop where
  tends : Tendsto M atTop (𝓝 m)
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ K n,
    ∃ y ∈ convexHull ℝ (range m), dist z y < ε
  bad : ∀ᶠ n in atTop, Bad ρ m (K n) (M n)

end
end Pessimal.Near
