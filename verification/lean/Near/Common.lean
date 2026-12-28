module

public import Packing.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

@[expose] public section

namespace Pessimal.Near
noncomputable section

def AffineCopy (H K : Set ℂ) : Prop := ∃ e : ℂ ≃ᵃ[ℝ] ℂ, e '' H = K

/-- Normalized candidates for a failure of the local strict inequality. -/
structure Bad (ρ : ℝ) (m : Fin 7 → ℂ) (K : Set ℂ) (M : Fin 7 → ℂ) : Prop where
  body : Body K
  small : area K ≤ 2*ρ*delta K
  nonaffine : ¬ AffineCopy (convexHull ℝ (Set.range m)) K
  fixed0 : M 0 = m 0
  fixed2 : M 2 = m 2
  fixed5 : M 5 = m 5
  point : ∀ i, M i ∈ K
  support : ∀ i, ∀ z ∈ K, det z (M (i+3)-M (i+4)) ≤ det (M i) (M (i+3)-M (i+4))
  near : ∀ R : ℝ, (∀ i, ‖m i‖ ≤ R) → ∀ z ∈ K, ‖z‖ ≤ R+1

end
end Pessimal.Near
