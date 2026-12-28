module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

/- Statements in the notation of the introduction.
   This file imports only Mathlib. No definition here depends on a
   triangulation, a certificate, a restriction to polygons or a solver. -/
namespace Pessimal.Manuscript
noncomputable section
open Set Metric MeasureTheory Filter Topology

def body (K : Set ℂ) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def packing (K : Set ℂ) (S : Set (Set ℂ)) : Prop :=
  (∀ T ∈ S, ∃ e : ℂ ≃ᵢ ℂ, e '' K = T) ∧ S.PairwiseDisjoint interior

def share (S : Set (Set ℂ)) (c : ℂ) (R : ℝ) : ℝ :=
  volume.real (closedBall c R ∩ ⋃₀ S) / (Real.pi * R^2)

def upperDensity (S : Set (Set ℂ)) (c : ℝ → ℂ) : ℝ :=
  limsup (fun R => share S (c R) R) atTop

def periodic (S : Set (Set ℂ)) : Prop :=
  let period := fun u : ℂ => (fun T => (fun z => u + z) '' T) '' S = S
  ∃ a b, LinearIndependent ℝ ![a,b] ∧ period a ∧ period b

def copies (K : Set ℂ) (a b w : ℂ) : Set (Set ℂ) :=
  {T | ∃ i j : ℤ, let v := (i:ℝ) • a + (j:ℝ) • b
    T = (fun z => v + z) '' K ∨ T = (fun z => v + (w - z)) '' K}

def double (K : Set ℂ) (S : Set (Set ℂ)) : Prop :=
  packing K S ∧ ∃ a b w : ℂ, LinearIndependent ℝ ![a,b] ∧ S = copies K a b w

def δ (K : Set ℂ) : ℝ :=
  sSup {d | ∃ S, packing K S ∧ upperDensity S (fun _ => 0) = d}

def δDL (K : Set ℂ) : ℝ :=
  sSup {d | ∃ S, double K S ∧ upperDensity S (fun _ => 0) = d}

def unitHeptagon : Set ℂ :=
  convexHull ℝ
    ((fun j : ℤ => (⟨Real.cos (2*j*(Real.pi/7)), Real.sin (2*j*(Real.pi/7))⟩ : ℂ)) '' Icc 0 6)

def heptagon (G : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ e : ℂ ≃ᵢ ℂ, e '' ((fun z => r • z) '' unitHeptagon) = G

/-- The actual family drawn in Figure 1, with the two periods and offset of Section 2.1. -/
def displayedPacking : Set (Set ℂ) :=
  let u := Real.cos (Real.pi/7)
  let v := Real.sin (Real.pi/7)
  let X := -6*u^2 + 7*u/2 + 11/4
  let Y := v*(10*u^2 - u - 7/2)
  copies unitHeptagon ⟨1+u,0⟩ ⟨0,2*Y⟩ ⟨X,Y⟩

def ρ : ℝ :=
  let u := Real.cos (Real.pi/7)
  2/97 * (-111 + 492*u - 356*u^2)

/-- Theorem 1, with the moving-center assertion following the theorem. -/
def regularHeptagon : Prop :=
  ∀ G, heptagon G →
    δ G = ρ ∧ δDL G = ρ ∧
    (∀ S, packing G S → ∀ c, upperDensity S c ≤ ρ) ∧
    ∃ e : ℂ ≃ᵃ[ℝ] ℂ, ∃ r : ℝ, 0 < r ∧
      (∀ x y, dist (e x) (e y) = r * dist x y) ∧ e '' unitHeptagon = G ∧
      let S := (fun P => e '' P) '' displayedPacking
      double G S ∧ (∀ c : ℝ → ℂ, Tendsto (fun R => share S (c R) R) atTop (𝓝 ρ)) ∧
      ∀ T, packing G T → periodic T → ∀ c, upperDensity T c = ρ →
        ∃ f : ℂ ≃ᵢ ℂ, (fun P => f '' P) '' S = T

/-- Theorem 2, with a single double lattice attaining a limit for all centers. -/
def universalBound : Prop :=
  ∀ K, body K → ∃ S, double K S ∧ 22/25 ≤ δDL K ∧
    ∀ c : ℝ → ℂ, Tendsto (fun R => share S (c R) R) atTop (𝓝 (δDL K))

/-- The local corollary leaves open what happens on affine images. -/
def localCorollary : Prop :=
  ∀ G, heptagon G → ∃ ε : ℝ, 0 < ε ∧
    ∀ K, body K → hausdorffDist K G < ε →
      δ G ≤ δ K ∧ (¬ (∃ e : ℂ ≃ᵃ[ℝ] ℂ, e '' G = K) → δ G < δ K)

/-- Section 11 gives strictness at the left endpoint. The two infima
need not be identified to prove these inequalities. -/
def densityInterval : Prop :=
  let a := sInf (δDL '' {K | body K})
  let b := sInf (δ '' {K | body K})
  22/25 < a ∧ a ≤ b ∧ b ≤ ρ

end
end Pessimal.Manuscript
