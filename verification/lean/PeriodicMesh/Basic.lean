module

public import Averaging.Mesh

@[expose] public section

/- A coherent perturbation of the lifting heights on the periodic set
of centers. Every disk test uses only points at distance at most four. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt)
open scoped Classical

def near (A : PlanePacking) (p : Pt) : Finset Pt :=
  (A.centersIn p 4).filter fun q => d2 p q ≤ 16

variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

theorem mem_near : q ∈ near A p ↔ q ∈ A.centers ∧ d2 p q ≤ 16 := by
  rw [near,Finset.mem_filter,A.mem_centersIn]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  apply Seven.inSquare_iff.mpr
  apply Seven.square_of_len
  rw [len,Real.sqrt_le_iff]
  exact ⟨by norm_num,by norm_num; exact h.2⟩

structure Triangulation (A : PlanePacking) (a b : ℂ) where
  height : Heights
  local_gener : ∀ p ∈ A.centers, Generic (near A p) height
  equivariance : ∀ k p q r s, excess height (liftPt a b k p) (liftPt a b k q)
    (liftPt a b k r) (liftPt a b k s) = excess height p q r s

namespace Triangulation

def star (T : Triangulation A a b) (p : Pt) : Finset Flag :=
  (flags (near A p) T.height).filter fun z => z.p = p

theorem mem_star {T : Triangulation A a b} {z : Flag} :
    z ∈ T.star p ↔ Dart (near A p) T.height z.p z.q z.r ∧ z.p = p := by
  rw [star,Finset.mem_filter,mem_flags]

/-- Keep the true empty-disk condition. The secondary height is used
only at the centers on exactly the same circle. -/
def Selected (T : Triangulation A a b) (p q r : Pt) : Prop :=
  Face A p q r ∧ ∀ s ∈ A.centers, excess pointSize p q r s = 0 →
    0 ≤ excess T.height p q r s

/-- All directed corners of the chosen list of face representatives
parametrize the selected triples modulo periods, exactly once. -/
structure Enumeration (T : Triangulation A a b) (M : Mesh A a b n) : Prop where
  chosen : ∀ e, T.Selected (M.x e) (M.y e) (M.z e)
  cover : ∀ {p q r}, T.Selected p q r → ∃ k e,
    liftPt a b k (M.x e) = p ∧ liftPt a b k (M.y e) = q ∧ liftPt a b k (M.z e) = r
  unique : ∀ {e f k}, liftPt a b k (M.x e) = M.x f → liftPt a b k (M.y e) = M.y f →
    liftPt a b k (M.z e) = M.z f → e = f

end Triangulation
end
end Pessimal.Averaging.H7
