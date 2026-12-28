module

public import Three
public import Heptagon.ShortTriples

@[expose] public section

/- Lemmas 3 and 4 with the actual copies as arguments. These proofs
use the pair estimate and the metric inequality alone. In particular
the strict inequality at the cutoff does not use the equality case
of Proposition 1. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Set Metric

variable {A B C : Set ℂ}

private theorem pair_pose (ha : UnitCopy A) (hb : UnitCopy B)
    (hab : Disjoint (interior A) (interior B)) :
    ∃ ω : Pt → ℝ, Nonoverlap ω (point A) (point B) ∧
      Same (normalAngle A) (ω (point A)) ∧ Same (normalAngle B) (ω (point B)) := by
  let ω (q : Pt) := if q = point A then normalAngle A else normalAngle B
  have ea : A = closedCopy (ω (point A)) (point A) := by simpa [ω] using ha.place
  have eb : B = closedCopy (ω (point B)) (point B) := by
    simpa [ω,(centers_ne ha hb hab).symm] using hb.place
  exact ⟨ω,clear_iff.mp (by rwa [← ea,← eb]),(ha.parameters ea).2,(hb.parameters eb).2⟩

theorem short_reverse (ha : UnitCopy A) (hb : UnitCopy B)
    (hab : Disjoint (interior A) (interior B)) :
    shortTransfer B A = -shortTransfer A B := by
  obtain ⟨ω,_,a,b⟩ := pair_pose ha hb hab
  have h := centers_ne ha hb hab
  rw [short_eq_flow h.symm b a,short_eq_flow h a b,flow_reverse ω h]

/-- Lemma 3. No length cutoff is needed for this estimate on F. -/
theorem transfer_cap (ha : UnitCopy A) (hb : UnitCopy B)
    (hab : Disjoint (interior A) (interior B)) :
    |shortTransfer A B| ≤ min (68/1000) (165/1000 * (length A B ^ 2 - (2*u)^2)) := by
  obtain ⟨ω,h,a,b⟩ := pair_pose ha hb hab
  have ne := centers_ne ha hb hab
  rw [short_eq_flow ne a b,length_eq]
  simpa only [cap,m,show (68:ℝ)/1000 = 17/250 by norm_num,
    show (165:ℝ)/1000 = 33/200 by norm_num] using Local.flow_bound ne h

private theorem sides (h : Small (center A) (center B) (center C)) :
    len (point A) (point B) ≤ 4 ∧ len (point B) (point C) ≤ 4 ∧
      len (point C) (point A) ≤ 4 := by
  obtain ⟨o,R,_,hR,ha,hb,hc⟩ := h
  have bound {U V : Set ℂ} (hu : center U ∈ sphere o R) (hv : center V ∈ sphere o R) :
      len (point U) (point V) ≤ 4 := by
    rw [← length_eq,length]
    have e := dist_triangle_right (center U) (center V) o
    rw [mem_sphere.mp hu,mem_sphere.mp hv] at e
    linarith
  exact ⟨bound ha hb,bound hb hc,bound hc ha⟩

private theorem DirectTriple.strict (h : DirectTriple A B C)
    (hr : Small (center A) (center B) (center C))
    (hl : 209/100 ≤ length A B ∨ 209/100 ≤ length B C ∨ 209/100 ≤ length C A) :
    critical < Pessimal.area (triangle A B C) + cycleSum A B C := by
  obtain ⟨ω,ea,eb,ec,h₁,h₂,h₃⟩ := represent h.first h.second h.third h.ab h.bc h.ca
  obtain ⟨e,f,g⟩ := turn_ne h.direct
  obtain ⟨lp,lq,lr⟩ := sides hr
  have area := h.area
  rw [displacement,displacement,vec_turn] at area
  have rad := (small_iff_ccw h.direct).mp hr
  have met : Local.Metrics (Pessimal.area (triangle A B C))
      (Local.side e h₁ lp) (Local.side f h₂ lq) (Local.side g h₃ lr) := by
    rw [area]
    refine ⟨div_nonneg h.direct.le (by norm_num),?_,?_⟩
    · simp only [Local.side]
      linarith only [rad]
    · simp only [Local.side,len_sq]
      unfold heron d2 Heptagon.turn
      ring
  have a := (h.first.parameters ea).2
  have b := (h.second.parameters eb).2
  have c := (h.third.parameters ec).2
  rw [cycleSum,J_eq_credit e a b,J_eq_credit f b c,J_eq_credit g c a]
  rcases met.alternative with hs|⟨x,y,z⟩
  · simpa only [Local.adjusted,Local.side,credit,add_assoc] using hs
  · simp only [Local.side,cut,← length_eq] at x y z
    exact False.elim (hl.elim x.not_ge (fun t => t.elim y.not_ge z.not_ge))

/-- Lemma 4. The side of length at least 2.09 can occur anywhere,
and the three input sets may be listed in either order. -/
theorem strict_if_long (ha : UnitCopy A) (hb : UnitCopy B) (hc : UnitCopy C)
    (hab : Disjoint (interior A) (interior B)) (hbc : Disjoint (interior B) (interior C))
    (hca : Disjoint (interior C) (interior A))
    (hr : Small (center A) (center B) (center C))
    (hl : 209/100 ≤ length A B ∨ 209/100 ≤ length B C ∨ 209/100 ≤ length C A) :
    critical < Pessimal.area (triangle A B C) + transfers A B C := by
  have hne : twice A B C ≠ 0 := Small.nondegenerate hr
    (centers_ne ha hb hab) (centers_ne hb hc hbc) (centers_ne hc ha hca)
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hd : DirectTriple A C B :=
      ⟨ha,hc,hb,hca.symm,hbc.symm,hab.symm,by rw [twice_swap]; exact neg_pos.mpr ht⟩
    rw [transfers,ite_eq_right ht.not_gt,← area_swap]
    apply hd.strict hr.swap
    unfold length at *
    rw [dist_comm (center A),dist_comm (center C) (center B),dist_comm (center B) (center A)]
    exact hl.elim (fun x => .inr (.inr x)) (fun t => t.elim (fun y => .inr (.inl y)) .inl)
  · have hd : DirectTriple A B C := ⟨ha,hb,hc,hab,hbc,hca,ht⟩
    rw [transfers,ite_eq_left ht]
    exact hd.strict hr hl

end
end Pessimal.Seven.Three
