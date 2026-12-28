module

public import Averaging.Disks
public import Averaging.Transfers

@[expose] public section

/- The averaging implication, separate from any particular construction
of a periodic triangulation and from the independent global upper bound. -/
namespace Pessimal.Averaging
noncomputable section
open Set

variable {K : Set ℂ} {S : Set (Set ℂ)} {A D ρ : ℝ}

/-- A bound checked only on saturated periodic families with sufficiently
long periods is a bound for every periodic packing. -/
theorem periodic_of_saturated (hK : Body K) (D : ℝ)
    (h : ∀ T a b, Family K T → Periods T a b → Wide a b D → Saturated K T →
      densityOf T (fun _ => 0) ≤ ρ) : PeriodicBound K ρ := by
  intro S hs hp
  obtain ⟨T,a,b,_,ht,_,htp,hw,hT,hle,_⟩ := extend hK hs hp D
  exact (hle _).trans (h T a b ht htp hw hT)

/-- For every planar convex body the packing density is the supremum
even over saturated doubly periodic packings. -/
theorem saturated_supremum (hK : Body K) :
    packingDensity K =
      sSup {d | ∃ S, Family K S ∧ DoublyPeriodic S ∧ Saturated K S ∧
        densityOf S (fun _ => 0) = d} := by
  let V := {d | ∃ S, Family K S ∧ DoublyPeriodic S ∧ Saturated K S ∧
    densityOf S (fun _ => 0) = d}
  have hu : ∀ d ∈ V, d ≤ packingDensity K := by
    rintro _ ⟨S,hs,_,_,rfl⟩
    exact hs.le_density
  have hv : V.Nonempty := by
    obtain ⟨S,a,b,_,hs,_,hp,_,hSat,_⟩ := extend hK (empty_family _) empty_periodic 10
    exact ⟨_,S,hs,hp.periodic,hSat,rfl⟩
  apply le_antisymm _ (csSup_le hv hu)
  apply PeriodicBound.global _ hK
  apply periodic_of_saturated hK 10
  intro S a b hs hp _ hSat
  exact le_csSup (s := V) ⟨_,hu⟩ ⟨S,hs,hp.periodic,hSat,rfl⟩

/-- Numerical data supplied by a periodic triangulation satisfying
(transferplan). The hypotheses Matches and Plan are explicit. No existence
of the geometric triangulation is assumed outside this input. -/
def TransferInput (K : Set ℂ) (A D : ℝ) : Prop :=
  ∀ S a b, Family K S → Periods S a b → Wide a b D → Saturated K S →
    ∃ m, ∃ T : Data (Fin (count S a b)) (Fin m), T.Matches S a b ∧ T.Plan A

theorem TransferInput.periodic (h : TransferInput K A D) (hK : Body K) (hA : 0 < A) :
    PeriodicBound K (area K / (2*A)) := by
  apply periodic_of_saturated hK D
  intro S a b hs hp hw hS
  obtain ⟨m,T,hm,ht⟩ := h S a b hs hp hw hS
  exact ht.density_le hm hA hK hs hp _

/-- The implication from periodic transfer plans to the global bound.
The second conclusion also allows disks whose centers move arbitrarily. -/
theorem average (hK : Body K) (hA : 0 < A) (h : TransferInput K A D) :
    packingDensity K ≤ area K / (2*A) ∧
    ∀ S, Family K S → ∀ c, densityOf S c ≤ area K / (2*A) :=
  ⟨(h.periodic hK hA).global hK,fun _ hs => (h.periodic hK hA).all hK hs⟩

/-- Equality forces saturation and equality at every face and every
paired edge in all matching plans, for any choice of finite labels. -/
theorem average_equality (hK : Body K) (hA : 0 < A) (h : TransferInput K A D)
    (hs : Family K S) (hp : DoublyPeriodic S) {c : ℝ → ℂ}
    (hd : densityOf S c = area K / (2*A)) :
    Saturated K S ∧
      ∀ a b, Periods S a b → ∀ {V F : Type} [Fintype V] [Fintype F] (T : Data V F),
        T.Matches S a b → T.Plan A → T.Tight A := by
  refine ⟨saturated_of_max hK hs hp (c := c) (fun T ht _ =>
    ((average hK hA h).2 T ht c).trans_eq hd.symm),?_⟩
  intro a b hp V F _ _ T hm ht
  exact (ht.density_eq hm hA hK hs hp c).mp hd

end
end Pessimal.Averaging
