module

public import Three.Model
public import Three.Transfer

@[expose] public section

/- The local proposition for three filled regular heptagons in the
   complex plane. One plane isometry must match all three bodies.
   Neither the centers nor the orientation marks are inputs. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Set

variable {A B C : Set ℂ}

theorem represent (ha : UnitCopy A) (hb : UnitCopy B) (hc : UnitCopy C)
    (hab : Disjoint (interior A) (interior B)) (hbc : Disjoint (interior B) (interior C))
    (hca : Disjoint (interior C) (interior A)) :
    ∃ ω : Pt → ℝ, A = closedCopy (ω (point A)) (point A) ∧
      B = closedCopy (ω (point B)) (point B) ∧ C = closedCopy (ω (point C)) (point C) ∧
      Nonoverlap ω (point A) (point B) ∧ Nonoverlap ω (point B) (point C) ∧
      Nonoverlap ω (point C) (point A) := by
  let ω (p : Pt) :=
    if p = point A then normalAngle A
    else if p = point B then normalAngle B else normalAngle C
  have ea : A = closedCopy (ω (point A)) (point A) := by simpa [ω] using ha.place
  have eb : B = closedCopy (ω (point B)) (point B) := by
    simpa [ω,(centers_ne ha hb hab).symm] using hb.place
  have ec : C = closedCopy (ω (point C)) (point C) := by
    simpa [ω,centers_ne hc ha hca,(centers_ne hb hc hbc).symm] using hc.place
  refine ⟨ω,ea,eb,ec,clear_iff.mp ?_,clear_iff.mp ?_,clear_iff.mp ?_⟩
  · rwa [← ea,← eb]
  · rwa [← eb,← ec]
  · rwa [← ec,← ea]

theorem model_iff {ω : Pt → ℝ} (ea : A = closedCopy (ω (point A)) (point A))
    (eb : B = closedCopy (ω (point B)) (point B))
    (ec : C = closedCopy (ω (point C)) (point C))
    (hab : point A ≠ point B) (hbc : point B ≠ point C) (hca : point C ≠ point A) :
    Congruent A B C ↔
      Marked ω (point A) (point B) (point C) ∨ Marked ω (point B) (point A) (point C) ∨
      Marked ω (point B) (point C) (point A) ∨ Marked ω (point C) (point B) (point A) ∨
      Marked ω (point C) (point A) (point B) ∨ Marked ω (point A) (point C) (point B) := by
  rw [congruent_iff (fun h => hab (congrArg point h)) (fun h => hbc (congrArg point h))
    (fun h => hca (congrArg point h))]
  simp only [marked_iff,← ea,← eb,← ec]

/-- Counterclockwise version with the three directed transfers displayed. -/
theorem ccw_bound (ha : UnitCopy A) (hb : UnitCopy B) (hc : UnitCopy C)
    (hab : Disjoint (interior A) (interior B)) (hbc : Disjoint (interior B) (interior C))
    (hca : Disjoint (interior C) (interior A))
    (hr : Small (center A) (center B) (center C)) (ht : 0 < twice A B C) :
    critical ≤ Pessimal.area (triangle A B C) + J A B C + J B C A + J C A B ∧
    (Pessimal.area (triangle A B C) + J A B C + J B C A + J C A B = critical ↔
      Congruent A B C) := by
  obtain ⟨ω,ea,eb,ec,h₁,h₂,h₃⟩ := represent ha hb hc hab hbc hca
  have harea : Pessimal.area (triangle A B C) =
      Heptagon.turn (point A) (point B) (point C) / 2 := by
    have h := twice_area A B C
    rw [abs_of_pos ht,twice_eq] at h
    linarith
  rw [twice_eq] at ht
  obtain ⟨hp,hq,hr'⟩ := turn_ne ht
  have ma := (ha.parameters ea).2
  have mb := (hb.parameters eb).2
  have mc := (hc.parameters ec).2
  rw [harea,J_eq_credit hp ma mb,J_eq_credit hq mb mc,J_eq_credit hr' mc ma,
    model_iff ea eb ec hp hq hr']
  exact Heptagon.local_area_bound ht h₁ h₂ h₃ ((small_iff_ccw ht).mp hr)

/-- Local area bound and equality up to a single plane isometry and
    permutation. The centers may be listed in either order. They need
    only lie on a common circle of radius at most two. -/
theorem local_area_bound (ha : UnitCopy A) (hb : UnitCopy B) (hc : UnitCopy C)
    (hab : Disjoint (interior A) (interior B)) (hbc : Disjoint (interior B) (interior C))
    (hca : Disjoint (interior C) (interior A))
    (hr : Small (center A) (center B) (center C)) :
    critical ≤ Pessimal.area (triangle A B C) + transfers A B C ∧
    (Pessimal.area (triangle A B C) + transfers A B C = critical ↔ Congruent A B C) := by
  have hne : twice A B C ≠ 0 := Small.nondegenerate hr
    (centers_ne ha hb hab) (centers_ne hb hc hbc) (centers_ne hc ha hca)
  rcases lt_or_gt_of_ne hne with hl|hl
  · have h : 0 < twice A C B := by rw [twice_swap]; exact neg_pos.mpr hl
    have e := ccw_bound ha hc hb hca.symm hbc.symm hab.symm hr.swap h
    rw [area_swap,congruent_swap (A := A) (B := B) (C := C)] at e
    rw [transfers,ite_eq_right hl.not_gt,cycleSum]
    simpa only [add_assoc] using e
  · rw [transfers,ite_eq_left hl,cycleSum]
    simpa only [add_assoc] using ccw_bound ha hb hc hab hbc hca hr hl

/-- The printed model itself satisfies the geometric hypotheses and
    realizes equality, so the bound is sharp. -/
theorem model_attains :
    let A := H
    let B := translate horizontal H
    let C := Pessimal.turn offset H
    UnitCopy A ∧ UnitCopy B ∧ UnitCopy C ∧
    Disjoint (interior A) (interior B) ∧ Disjoint (interior B) (interior C) ∧
    Disjoint (interior C) (interior A) ∧ Small (center A) (center B) (center C) ∧
    Pessimal.area (triangle A B C) + transfers A B C = critical := by
  let U := H
  let V := translate horizontal H
  let W := Pessimal.turn offset H
  have hu : UnitCopy U := ⟨IsometryEquiv.refl ℂ,by change id '' H = H; simp⟩
  have hv : UnitCopy V := ⟨IsometryEquiv.addLeft horizontal,rfl⟩
  have hw : UnitCopy W := turn_congruent _ _
  have huv : Disjoint (interior U) (interior V) := by
    simpa [U,V,doubleCopy,periodVec] using
      (article_clear (i := (false,0,0)) (j := (false,1,0)) (by decide))
  have hvw : Disjoint (interior V) (interior W) := by
    simpa [V,W,doubleCopy,periodVec] using
      (article_clear (i := (false,1,0)) (j := (true,0,0)) (by decide))
  have hwu : Disjoint (interior W) (interior U) := by
    simpa [W,U,doubleCopy,periodVec] using
      (article_clear (i := (true,0,0)) (j := (false,0,0)) (by decide))
  obtain ⟨ω,eu,ev,ew,_⟩ := represent hu hv hw huv hvw hwu
  have hm : Marked ω (point U) (point V) (point W) := by
    rw [marked_iff,← eu,← ev,← ew]
    refine ⟨IsometryEquiv.refl ℂ,?_⟩
    change id '' H = H ∧ id '' V = V ∧ id '' W = W
    simp
  have ha : 3 < |Heptagon.turn (point U) (point V) (point W)| := by
    rw [hm.metrics.2.2.2]
    have h := critical_bounds.1
    unfold critical at h
    linarith
  have hne : Heptagon.turn (point U) (point V) (point W) ≠ 0 := by
    intro h
    rw [h,abs_zero] at ha
    norm_num at ha
  have hr : Small (center U) (center V) (center W) := by
    apply (small_iff hne).mpr
    obtain ⟨h₁,h₂,h₃⟩ := hm.lengths
    apply le_trans (mul_le_mul (mul_le_mul h₁.2.le h₂.2.le (len_nonneg _ _) (by norm_num))
      h₃.2.le (len_nonneg _ _) (by norm_num))
    linarith
  refine ⟨hu,hv,hw,huv,hvw,hwu,hr,(local_area_bound hu hv hw huv hvw hwu hr).2.mpr ?_⟩
  refine ⟨IsometryEquiv.refl ℂ,?_⟩
  change (fun K : Set ℂ => id '' K) '' model = model
  simp

end
end Pessimal.Seven.Three
