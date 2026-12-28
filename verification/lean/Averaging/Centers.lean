module

public import Averaging.Theorem
public import Packing.Article

@[expose] public section

/- A periodic heptagon family in the angle convention of the local lemma.
Relate the orbit count to actual center representatives in the period cell.
Saturation gives a center strictly within distance two. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Set Metric
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)

variable {A : PlanePacking} {S : Set (Set ℂ)} {a b : ℂ}

theorem density_ratio : area H / (2 * critical) = density := by
  rw [Seven.H_area,density_eq]

theorem family (A : PlanePacking) : Family H (copies A) := by
  have hr : Family regular (copies A) := by
    constructor
    · rintro _ ⟨p,_,rfl⟩
      exact closedCopy_congruent _ _
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn
      have hne : p ≠ q := by intro h; subst q; exact hn rfl
      unfold Function.onFun
      rw [← openCopy_interior,← openCopy_interior]
      exact disjoint_left.mpr fun x hx hy => A.clear p hp q hq hne (toPt x) hx hy
  apply hr.of_isometry (e := IsometryEquiv.neg ℂ)
  rw [Seven.H_eq,turn,image_image]
  change (fun x : ℂ => -(0-x)) '' regular = regular
  simp

theorem periods (h : Seven.Periods A a b) : Periods (copies A) a b := by
  refine ⟨h.indep,fun n => ?_⟩
  have he (p : Pt) : translate (periodVec a b n) (closedCopy (A.mark p) p) =
      closedCopy (A.mark (liftPt a b n p)) (liftPt a b n p) := by
    rw [h.mark,Seven.translate_closedCopy]
    rfl
  unfold IsPeriod
  ext B
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,h.mem n p hp,he p⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨_,h.mem (-n) p hp,rfl⟩,by
      rw [he,Seven.liftPt_comp,add_neg_cancel,Seven.liftPt_zero]⟩

theorem count_centers (h : Seven.Periods A a b) :
    (reps A a b).card = count (copies A) a b := by
  have he := (periods h).density Seven.H_body (family A) (fun _ => 0)
  rw [h.quotient,← Seven.H_area,div_left_inj₀ (abs_pos.mpr h.indep).ne',
    mul_left_inj' (area_pos Seven.H_body).ne'] at he
  exact_mod_cast he

theorem sparse (h : Seven.Periods A a b) (D : ℝ) :
    ∃ a' b', Seven.Periods A a' b' ∧ Wide a' b' D := by
  obtain ⟨k,_,hp,hw⟩ := (periods h).sparse D
  let idx (n : ℤ × ℤ) := ((k : ℤ) * n.1, (k : ℤ) * n.2)
  have he (n : ℤ × ℤ) (p : Pt) :
      liftPt ((k:ℝ) • a) ((k:ℝ) • b) n p = liftPt a b (idx n) p := by
    rw [liftPt,liftPt,scale_period]
    simp only [idx,periodVec,Int.cast_mul,Int.cast_natCast,smul_add,smul_smul]
  exact ⟨_,_,⟨hp.indep,fun n p hm => by rw [he]; exact h.mem _ _ hm,
    fun n p => by rw [he,h.mark]⟩,hw⟩

theorem spacing {p q : Pt} (hp : p ∈ A.centers) (hq : q ∈ A.centers) (hn : p ≠ q) :
    m ≤ len p q := ((A.clear p hp q hq hn).along hn).incirc

theorem covering (h : Saturated H (copies A)) (z : Pt) :
    ∃ p ∈ A.centers, d2 z p < 4 := by
  obtain ⟨_,⟨p,hp,rfl⟩,w,hw,hw'⟩ := h.meets (IsometryEquiv.addLeft z.asC)
  change w ∈ interior (translate z.asC (closedCopy t origin)) at hw'
  rw [Seven.translate_closedCopy,show origin.asC = 0 from rfl,add_zero,
    toPt_asC,← openCopy_interior] at hw'
  rw [← openCopy_interior] at hw
  have h₁ := interior_disk (w := t) (p := z) (X := toPt w) hw'
  have h₂ := interior_disk (w := A.mark p) (p := p) (X := toPt w) hw
  exact ⟨p,hp,by linarith only [d2_triangle z p (toPt w),h₁,h₂]⟩

/-- The specific disk estimate printed for the unit-circumradius body. -/
theorem disk_estimate (hs : Family H S) (hb : PeriodicBound H density)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    fraction (⋃₀ S) c R ≤ density * (1+4/√R)^2 * (1+1/R+√(2/R))^2 := by
  have h₀ : (0 : ℂ) ∈ H := interior_subset (open_at_center t origin)
  have hh : H ⊆ closedBall (0:ℂ) 1 := copy_disk _ _
  obtain ⟨p,hp⟩ := marks_of_disk hs h₀ hh
  exact sqrt_bound Seven.H_body hs hp hb (by norm_num) c hR

end
end Pessimal.Averaging.H7
