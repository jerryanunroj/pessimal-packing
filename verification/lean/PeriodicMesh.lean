module

public import PeriodicMesh.Rigidity
public import PeriodicMesh.Finiteness

@[expose] public section

/- The heptagon density and its periodic equality case, from the
paired-transfer proof on an actual periodic Delaunay triangulation.
The construction allows cocircular centers and retains the original
heptagons, centers, orientations and wide periods. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H articlePacking article_double article_density)

theorem paired_densities : packingDensity H = density ∧ dlDensity H = density := by
  have lo := (article_density _).symm.trans_le article_double.le_density
  have mid := Seven.H_body.dlDensity_le
  have hi := paired_transfer.1
  exact ⟨hi.antisymm (lo.trans mid),(mid.trans hi).antisymm lo⟩

/-- The explicit density, attainment and periodic uniqueness for the
article's heptagon. The only global upper bound used is paired_transfer. -/
theorem regular_heptagon :
    let u := Real.cos (Real.pi/7)
    let ρ := 2/97 * (-111+492*u-356*u^2)
    packingDensity H = ρ ∧ dlDensity H = ρ ∧ DoubleLattice H articlePacking ∧
    (∀ c, densityOf articlePacking c = ρ) ∧
    (∀ S, Family H S → ∀ c, densityOf S c ≤ ρ) ∧
    (∀ S, Family H S →
      (∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b) →
      densityOf S (fun _ => 0) = ρ →
      ∃ e : ℂ ≃ᵢ ℂ, (fun T => e '' T) '' articlePacking = S) :=
  ⟨paired_densities.1,paired_densities.2,article_double,article_density,paired_transfer.2,
    fun _ hs hp hd => paired_unique hs (doublyPeriodic_iff.mpr hp) hd⟩

end
end Pessimal.Averaging.H7
