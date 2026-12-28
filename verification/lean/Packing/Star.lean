module

public import Packing.Orbits
public import KernelH.Marked

@[expose] public section

/- A strict local deficit in a periodic configuration has a fixed positive
size. Keep track of the marked and ordered vertices. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Heptagon.ShortEdge Set Metric
open scoped Classical

variable {a b : ℂ} {p q r : Pt} {A : PlanePacking}

/-- The rigidity implication needed from the local heptagon inequality. -/
def LocalRigid : Prop :=
  ∀ {ω : Pt → ℝ} {p q r : Pt}, 0 < Heptagon.turn p q r →
    Nonoverlap ω p q → Nonoverlap ω q r → Nonoverlap ω r p →
    len p q ≤ 4 → len q r ≤ 4 → len r p ≤ 4 →
    len p q * len q r * len r p ≤ 4 * Heptagon.turn p q r →
    Heptagon.turn p q r / 2 + credit ω p q r + credit ω q r p + credit ω r p q ≤ critical →
    Marked ω p q r ∨ Marked ω q p r ∨ Marked ω q r p ∨ Marked ω r q p ∨
      Marked ω r p q ∨ Marked ω p r q

def gap (ω : Pt → ℝ) (p q r : Pt) : ℝ :=
  Heptagon.turn p q r / 2 + credit ω p q r + credit ω q r p + credit ω r p q - critical

structure Tight (A : PlanePacking) (p q r : Pt) : Prop where
  first : p ∈ A.centers
  second : q ∈ A.centers
  third : r ∈ A.centers
  ccw : 0 < Heptagon.turn p q r
  side1 : len p q ≤ 4
  side2 : len q r ≤ 4
  side3 : len r p ≤ 4
  radius : len p q * len q r * len r p ≤ 4 * Heptagon.turn p q r
  equality : gap A.mark p q r = 0

theorem Tight.marked (h : Tight A p q r) (hl : LocalRigid) :
    Marked A.mark p q r ∨ Marked A.mark q p r ∨ Marked A.mark q r p ∨ Marked A.mark r q p ∨
      Marked A.mark r p q ∨ Marked A.mark p r q := by
  obtain ⟨ne1,ne2,ne3⟩ := turn_ne h.ccw
  exact hl h.ccw (A.clear _ h.first _ h.second ne1) (A.clear _ h.second _ h.third ne2)
    (A.clear _ h.third _ h.first ne3) h.side1 h.side2 h.side3 h.radius
    (sub_eq_zero.mp h.equality).le

structure Star (A : PlanePacking) (p : Pt) : Prop where
  start : ∃ q r, Tight A p q r
  near : ∀ q ∈ A.centers, p ≠ q → len p q < 2 → ∃ r, Tight A p q r

theorem liftPt_len (a b : ℂ) (n : ℤ × ℤ) (p q : Pt) :
    len (liftPt a b n p) (liftPt a b n q) = len p q := by
  rw [len,len,liftPt_isometry]

theorem liftPt_arg (a b : ℂ) (n : ℤ × ℤ) (p q : Pt) :
    arg (liftPt a b n p) (liftPt a b n q) = arg p q := by
  by_cases h : p = q
  · subst q
    simp [arg]
  have h' := (liftPt_inj a b n).ne h
  rw [arg,arg,dite_eq_right h,dite_eq_right h']
  congr 1
  funext x
  rw [liftPt_len]
  simp only [liftPt,toPt,Pt.asC,Complex.add_re,Complex.add_im,
    add_sub_add_left_eq_sub]

theorem liftPt_turn (a b : ℂ) (n : ℤ × ℤ) (p q r : Pt) :
    Heptagon.turn (liftPt a b n p) (liftPt a b n q) (liftPt a b n r) =
      Heptagon.turn p q r := by
  simp only [Heptagon.turn,liftPt,toPt,Pt.asC,Complex.add_re,Complex.add_im,
    add_sub_add_left_eq_sub]

theorem Periods.credit_eq (h : Periods A a b) (n : ℤ × ℤ) (p q r : Pt) :
    credit A.mark (liftPt a b n p) (liftPt a b n q) (liftPt a b n r) =
      credit A.mark p q r := by
  simp only [credit,liftPt_len,flow,phaseA,phaseB,h.mark,liftPt_arg]

theorem Periods.gap_eq (h : Periods A a b) (n : ℤ × ℤ) (p q r : Pt) :
    gap A.mark (liftPt a b n p) (liftPt a b n q) (liftPt a b n r) =
      gap A.mark p q r := by
  rw [gap,gap,liftPt_turn,h.credit_eq,h.credit_eq,h.credit_eq]


theorem Tight.lift (h : Tight A p q r) (ha : Periods A a b) (n : ℤ × ℤ) :
    Tight A (liftPt a b n p) (liftPt a b n q) (liftPt a b n r) := by
  refine ⟨ha.mem n _ h.first,ha.mem n _ h.second,ha.mem n _ h.third,?_,?_,?_,?_,?_,?_⟩
  · rw [liftPt_turn]; exact h.ccw
  · rw [liftPt_len]; exact h.side1
  · rw [liftPt_len]; exact h.side2
  · rw [liftPt_len]; exact h.side3
  · rw [liftPt_len,liftPt_len,liftPt_len,liftPt_turn]; exact h.radius
  · rw [ha.gap_eq]; exact h.equality

theorem Star.lift (h : Star A p) (ha : Periods A a b) (n : ℤ × ℤ) :
    Star A (liftPt a b n p) := by
  constructor
  · obtain ⟨q,r,he⟩ := h.start
    exact ⟨_,_,he.lift ha n⟩
  · intro q hq hn hd
    have eq : liftPt a b n (liftPt a b (-n) q) = q := by
      rw [liftPt_comp, add_neg_cancel, liftPt_zero]
    have hne : p ≠ liftPt a b (-n) q := fun he => hn (by rw [he,eq])
    have hl : len p (liftPt a b (-n) q) < 2 := by
      rw [← liftPt_len a b n,eq]
      exact hd
    obtain ⟨r,he⟩ := h.near _ (ha.mem (-n) _ hq) hne hl
    exact ⟨_,by rw [← eq]; exact he.lift ha n⟩

theorem square_of_len {R : ℝ} (h : len p q ≤ R) :
    q.asC ∈ square p.asC R := by
  apply disk_in_square
  rw [mem_closedBall,dist_eq_norm]
  rw [len,d2_complex,Real.sqrt_sq (norm_nonneg _)] at h
  exact h

private theorem finite_gap (A : PlanePacking) (p : Pt) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ A.centersIn p 4, ∀ r ∈ A.centersIn p 4,
      0 < gap A.mark p q r → δ ≤ gap A.mark p q r := by
  let T := A.centersIn p 4
  let J := (T ×ˢ T).filter (fun v => 0 < gap A.mark p v.1 v.2)
  by_cases h : J.Nonempty
  · obtain ⟨v,hv,hmin⟩ := J.exists_min_image (fun v => gap A.mark p v.1 v.2) h
    refine ⟨_,(Finset.mem_filter.mp hv).2,?_⟩
    intro q hq r hr hg
    exact hmin (q,r) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,hr⟩,hg⟩)
  · refine ⟨1,zero_lt_one,?_⟩
    intro q hq r hr hg
    exact (h ⟨(q,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,hr⟩,hg⟩⟩).elim

theorem Periods.gap_size (ha : Periods A a b) (p : Pt) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 6*critical ∧ ∀ n q r,
      q ∈ A.centers → r ∈ A.centers →
      len (liftPt a b n p) q ≤ 4 → len r (liftPt a b n p) ≤ 4 →
      0 < gap A.mark (liftPt a b n p) q r → δ ≤ gap A.mark (liftPt a b n p) q r := by
  obtain ⟨δ,hδ,he⟩ := finite_gap A p
  refine ⟨min δ (6*critical),lt_min hδ (mul_pos (by norm_num) critical_pos),min_le_right _ _,?_⟩
  intro n q r hq hr h1 h2 hg
  have eq (s : Pt) : liftPt a b (-n) (liftPt a b n s) = s := by
    rw [liftPt_comp, neg_add_cancel, liftPt_zero]
  rw [← ha.gap_eq (-n),eq] at hg ⊢
  rw [← liftPt_len a b (-n),eq] at h1
  rw [len_symm,← liftPt_len a b (-n),eq] at h2
  exact (min_le_left _ _).trans (he _ (A.mem_centersIn.mpr ⟨ha.mem _ _ hq,square_of_len h1⟩)
    _ (A.mem_centersIn.mpr ⟨ha.mem _ _ hr,square_of_len h2⟩) hg)

end
end Pessimal.Seven

