module

public import PeriodicMesh.Basic
public import PeriodicStars.Local

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

/-- Subtracting an arbitrary linear function from the squared norm
does not affect the lifted excess. -/
theorem disk_excess (C p q r s : Pt) :
    excess pointSize p q r s = Heptagon.turn p q r * (d2 C s - d2 C p) -
      Heptagon.turn p s r * (d2 C q - d2 C p) -
      Heptagon.turn p q s * (d2 C r - d2 C p) := by
  unfold excess pointSize Heptagon.turn d2
  ring

theorem lift_point_excess (a b : ℂ) (k : ℤ × ℤ) (p q r s : Pt) :
    excess pointSize (liftPt a b k p) (liftPt a b k q) (liftPt a b k r) (liftPt a b k s) =
      excess pointSize p q r s := by
  rw [disk_excess (liftPt a b k p),disk_excess p]
  simp only [Seven.liftPt_turn,Seven.liftPt_isometry]

theorem lift_undo (a b : ℂ) (k : ℤ × ℤ) (p : Pt) :
    liftPt a b k (liftPt a b (-k) p) = p := by
  rw [Seven.liftPt_comp,add_neg_cancel,Seven.liftPt_zero]

theorem Face.lift (h : Face A p q r) (hp : Seven.Periods A a b) (k : ℤ × ℤ) :
    Face A (liftPt a b k p) (liftPt a b k q) (liftPt a b k r) := by
  obtain ⟨C,he,hf,hm⟩ := h.circle
  refine ⟨hp.mem _ _ h.first,hp.mem _ _ h.second,hp.mem _ _ h.third,
    by rw [Seven.liftPt_turn]; exact h.direct,liftPt a b k C,?_,?_,?_⟩
  · simpa only [Seven.liftPt_isometry] using he
  · simpa only [Seven.liftPt_isometry] using hf
  intro s hs
  rw [Seven.liftPt_isometry,← lift_undo a b k s,Seven.liftPt_isometry]
  exact hm _ (hp.mem (-k) s hs)

/-- Every possible tie occurs inside the local patch. -/
theorem Face.tied_near (h : Face A p q r) (hSat : Saturated H (copies A))
    (hs : s ∈ A.centers) (he : excess pointSize p q r s = 0) : s ∈ near A p := by
  obtain ⟨C,hq,hr,hm⟩ := h.circle
  rw [disk_excess C,← hq,← hr,sub_self,mul_zero,mul_zero,sub_zero,sub_zero] at he
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h.direct.ne')
  obtain ⟨z,hz,hz'⟩ := covering hSat C
  have hd := d2_triangle p s C
  rw [d2_symm p C,d2_symm s C,he'] at hd
  exact mem_near.mpr ⟨hs,by linarith only [hd,hm z hz,hz']⟩

theorem Face.patch (h : Face A p q r) (hSat : Saturated H (copies A)) :
    p ∈ near A p ∧ q ∈ near A p ∧ r ∈ near A p := by
  exact ⟨mem_near.mpr ⟨h.first,by norm_num⟩,
    h.tied_near hSat h.second (by simp [excess]),
    h.tied_near hSat h.third (by simp [excess])⟩

namespace Triangulation

variable {T : Triangulation A a b}

theorem Selected.rotate (h : T.Selected p q r) : T.Selected q r p := by
  refine ⟨h.1.rotate,?_⟩
  intro s hs he
  rw [excess_cycle] at he ⊢
  exact h.2 s hs he

theorem Selected.lift (h : T.Selected p q r) (hp : Seven.Periods A a b) (k : ℤ × ℤ) :
    T.Selected (liftPt a b k p) (liftPt a b k q) (liftPt a b k r) := by
  refine ⟨h.1.lift hp k,?_⟩
  intro s hs he
  rw [← lift_undo a b k s,lift_point_excess] at he
  rw [← lift_undo a b k s,T.equivariance]
  exact h.2 _ (hp.mem (-k) s hs) he

theorem selected_of_dart (T : Triangulation A a b) (hSat : Saturated H (copies A))
    (hd : Dart (near A p) T.height p q r) : T.Selected p q r := by
  have hf := T.face hSat hd
  exact ⟨hf,fun s hs he => hd.lower s (hf.tied_near hSat hs he)⟩

theorem strict (T : Triangulation A a b) (hSat : Saturated H (copies A))
    (h : T.Selected p q r) (hs : s ∈ A.centers) (hp : s ≠ p) (hq : s ≠ q) (hr : s ≠ r) :
    0 < excess pointSize p q r s ∨
      (excess pointSize p q r s = 0 ∧ 0 < excess T.height p q r s) := by
  rcases (h.1.excess_nonneg hs).eq_or_lt with he | he
  · obtain ⟨h1,h2,h3⟩ := h.1.patch hSat
    have hn := (T.local_gener p h.1.first).unique _ h1 _ h2 _ h3 _
      (h.1.tied_near hSat hs he.symm) h.1.direct hp hq hr
    exact Or.inr ⟨he.symm,lt_of_le_of_ne (h.2 _ hs he.symm) hn.symm⟩
  · exact Or.inl he

theorem Selected.dart (h : T.Selected p q r) (hSat : Saturated H (copies A)) :
    Dart (near A p) T.height p q r := by
  obtain ⟨h1,h2,h3⟩ := h.1.patch hSat
  refine ⟨h1,h2,h3,h.1.direct,?_⟩
  intro s hs
  have hc := (mem_near.mp hs).1
  by_contra! hn
  have he := (T.local_gener p h.1.first).preserve _ h1 _ h2 _ hs _ h3
    (by rw [excess_flip]; exact neg_nonneg.mpr hn.le)
  rw [excess_flip,neg_nonneg] at he
  exact hn.not_ge (h.2 _ hc (le_antisymm he (h.1.excess_nonneg hc)))

theorem star_iff {z : Flag} (hSat : Saturated H (copies A)) :
    z ∈ T.star p ↔ T.Selected z.p z.q z.r ∧ z.p = p := by
  rw [mem_star]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨T.selected_of_dart hSat h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.dart hSat,rfl⟩

theorem Selected.unique (h : T.Selected p q r) (g : T.Selected p q s)
    (hSat : Saturated H (copies A)) : r = s :=
  (h.dart hSat).unique (g.dart hSat) (T.local_gener p h.1.first)

theorem Selected.opposite (h : T.Selected p q r) (hSat : Saturated H (copies A)) :
    ∃ s, T.Selected q p s := by
  have hd := h.dart hSat
  obtain ⟨s,hs⟩ := hd.reverse (T.outside hSat h.1.first hd.distinct)
  exact ⟨s,(T.selected_of_dart hSat hs.rot).rotate.rotate⟩

end Triangulation

end
end Pessimal.Averaging.H7
