module

public import Averaging.Mesh
public import Packing.Heptagon

@[expose] public section

/- The conditional averaging implication is in Averaging.Theorem.
This module obtains saturation from the separate global theorem.
PeriodicMesh constructs the actual periodic triangulation and proves
the global bound and equality case directly by paired transfers. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies)

variable {S : Set (Set ℂ)} {a b : ℂ} {c : ℝ → ℂ}

/-- The explicit bound in the averaging lemma, using only the
transfer-plan input and the area and constants of the heptagon. -/
theorem average_of_plans (h : TransferInput H critical 10) :
    packingDensity H ≤ density ∧ ∀ S, Family H S → ∀ c, densityOf S c ≤ density := by
  rw [← density_ratio]
  exact average Seven.H_body critical_pos h

/-- The maximizing periodic family is saturated, with no triangulation or
transfer-plan hypothesis. -/
theorem saturated (hs : Family H S) (hp : DoublyPeriodic S)
    (hd : densityOf S c = density) : Saturated H S :=
  saturated_of_density Seven.H_body hs hp (hd.trans Seven.densities.1.symm)

theorem saturated_of_periods (hs : Family H S)
    (hp : ∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b)
    (hd : densityOf S c = density) : Saturated H S :=
  saturated hs (doublyPeriodic_iff.mpr hp) hd

/-- Every matching finite transfer plan on a maximizer attains both
of its inequalities with equality at every occurrence. -/
theorem equality {V F : Type*} [Fintype V] [Fintype F] {T : Data V F}
    (hs : Family H S) (hp : Periods S a b) (hd : densityOf S c = density)
    (hm : T.Matches S a b) (ht : T.Plan critical) :
    Saturated H S ∧ T.Tight critical :=
  ⟨saturated hs hp.periodic hd,(ht.density_eq hm critical_pos Seven.H_body hs hp c).mp
    (hd.trans density_ratio.symm)⟩

/-- With concrete periodic face data the two transfer inequalities follow
from the local results and saturation. Only the mesh and its bookkeeping
conditions need to be supplied. -/
theorem Mesh.maximizer {A : PlanePacking} {n : ℕ} (M : Mesh A a b n)
    (h : Seven.Periods A a b) (hl : M.Layout h) (hd : densityOf (copies A) c = density) :
    Saturated H (copies A) ∧ (M.data h).Tight critical ∧
      ∀ f, Model A (M.points f 0) (M.points f 1) (M.points f 2) := by
  have hs := saturated (family A) (periods h).periodic hd
  exact ⟨hs,M.rigidity h hl hs hd⟩

end
end Pessimal.Averaging.H7
