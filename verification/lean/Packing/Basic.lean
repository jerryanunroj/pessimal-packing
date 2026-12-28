module

public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/- Plane geometry and the half-length parallelogram problem. -/
namespace Pessimal
noncomputable section
open MeasureTheory

def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

def area (K : Set ℂ) : ℝ := volume.real K

structure Body (K : Set ℂ) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interior_nonempty : (interior K).Nonempty

def sym (K : Set ℂ) : Set ℂ :=
  {z | ∃ p ∈ K, ∃ q ∈ K, p - q = 2 * z}

def Seg (K : Set ℂ) (z p : ℂ) : Prop := p ∈ K ∧ p + z ∈ K

def F (K : Set ℂ) (z : ℂ) : ℝ :=
  sSup {t | ∃ p q, Seg K z p ∧ Seg K z q ∧ det z (p - q) = t}

def delta (K : Set ℂ) : ℝ := sInf (F K '' frontier (sym K))

/-- Uniform lower bound for the half-length parallelogram areas. -/
def ChordBound (K : Set ℂ) (d : ℝ) : Prop :=
  ∀ z ∈ frontier (sym K), ∃ p q, Seg K z p ∧ Seg K z q ∧ d ≤ det z (p - q)

end
end Pessimal
