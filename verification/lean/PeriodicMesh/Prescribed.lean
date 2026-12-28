module

public import PeriodicMesh.Basic

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

open Seven (reduced reduced_lift lift_reduced closedCopy_center translate_closedCopy)

variable {S : Set (Set ℂ)}

/-- Use periodic orientations for the specified sublattice. The count of
representatives refers to these same periods, even if the family has
additional symmetries. -/
theorem represent_at (hf : Family H S) (hper : Periods S a b) :
    ∃ A, Seven.Periods A a b ∧ S = copies A := by
  have hs := Seven.family_H hf
  have hab := hper.indep
  let C : Set Pt := {p | ∃ w, closedCopy w p ∈ S}
  have ht {p : Pt} {w : ℝ} (hp : closedCopy w p ∈ S) (n : ℤ × ℤ) :
      closedCopy w (liftPt a b n p) ∈ S := by
    have hg := hper.mem n hp
    rwa [translate_closedCopy] at hg
  have hc (n : ℤ × ℤ) (p : Pt) (hp : p ∈ C) : liftPt a b n p ∈ C := by
    obtain ⟨w,hw⟩ := hp
    exact ⟨w,ht hw n⟩
  let ω : Pt → ℝ := fun p => if h : p ∈ C then h.choose else 0
  have hω (p : Pt) (hp : p ∈ C) : closedCopy (ω p) p ∈ S := by
    unfold ω
    rw [dite_eq_left hp]
    exact hp.choose_spec
  let φ := fun p => ω (reduced hab p)
  have hh (p : Pt) (hp : p ∈ C) : closedCopy (φ p) p ∈ S := by
    have hg := ht (hω (reduced hab p) (hc _ _ hp)) (cellIndex hab p.asC)
    rw [lift_reduced] at hg
    exact hg
  have clear : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Nonoverlap φ p q := by
    intro p hp q hq hne z hx hy
    have hd : Disjoint (interior (closedCopy (φ p) p)) (interior (closedCopy (φ q) q)) :=
      hs.2 (hh p hp) (hh q hq) (fun e => hne (closedCopy_center e))
    rw [← openCopy_interior,← openCopy_interior] at hd
    exact disjoint_left.mp hd (show z.asC ∈ openCopy (φ p) p from hx) hy
  let A : PlanePacking := ⟨C,φ,clear⟩
  refine ⟨A,⟨hab,hc,?_⟩,?_⟩
  · intro n p
    exact congrArg ω (reduced_lift hab n p)
  · ext H
    constructor
    · intro hH
      obtain ⟨e,he⟩ := hs.1 H hH
      obtain ⟨p,w,hp⟩ := all_isometries e
      have he' := he.symm.trans hp
      have hc' : p ∈ C := ⟨w,he' ▸ hH⟩
      refine ⟨p,hc',?_⟩
      by_contra hn
      have hd : Disjoint (interior H) (interior (closedCopy (φ p) p)) :=
        hs.2 hH (hh p hc') hn
      rw [he'] at hd
      exact disjoint_left.mp hd (open_at_center _ _) (open_at_center _ _)
    · rintro ⟨p,hp,rfl⟩
      exact hh p hp

/-- Renaming center representatives by a finite initial interval
has no effect on the angle, area, transfer or pairing data. -/
theorem number_centers {V : Type} [Fintype V] {T : Data V (Fin n)}
    (hm : T.Matches S a b) (ht : T.Plan critical) :
    ∃ U : Data (Fin (count S a b)) (Fin n), U.Matches S a b ∧ U.Plan critical := by
  let e := Fintype.equivFinOfCardEq hm.centers
  let U : Data (Fin (count S a b)) (Fin n) :=
    ⟨fun z => e (T.vertex z),T.angle,T.size,T.transfer,T.opposite⟩
  refine ⟨U,⟨⟨hm.face,?_⟩,Fintype.card_fin _,hm.partition⟩,⟨ht.face,ht.edge⟩⟩
  intro v
  rw [← hm.star (e.symm v)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [U,Equiv.eq_symm_apply]

theorem transfer_of_geometry (g : GeometryInput) : TransferInput H critical 10 := by
  intro S a b hf hp hw hSat
  obtain ⟨A,h,rfl⟩ := represent_at hf hp
  obtain ⟨n,M,hM⟩ := g A a b h hw hSat
  exact ⟨n,number_centers (M.compatible h hM) (M.plan h hSat)⟩

end
end Pessimal.Averaging.H7
