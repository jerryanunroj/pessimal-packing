module

public import Packing.Net

@[expose] public section

/- The contribution of one orbit per period cell, and a lower bound for
center counts in large squares. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set Metric MeasureTheory Filter Topology
open scoped Classical

variable {a b : ℂ} {p q : Pt} {A : PlanePacking} {D R : ℝ}

theorem inSquare_iff : InSquare R (shift q p) ↔ p.asC ∈ square q.asC R := Iff.rfl

theorem inSquare_origin_iff : InSquare R p ↔ p.asC ∈ square 0 R := by
  simp [square,Pt.asC,InSquare]

theorem square_zero_mem_iff {z : ℂ} : z ∈ square 0 R ↔ |z.re| ≤ R ∧ |z.im| ≤ R := by
  simp [square]

theorem square_add {x y : ℂ} {r s : ℝ} (hx : x ∈ square 0 r) (hy : y ∈ square 0 s) :
    x+y ∈ square 0 (r+s) := by
  rw [square_zero_mem_iff] at hx hy ⊢
  exact ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
    (abs_add_le _ _).trans (add_le_add hx.2 hy.2)⟩

theorem bounded_orbits (A : PlanePacking) (a b : ℂ) :
    {p ∈ A.centers | p.asC ∈ cell a b}.Finite := by
  obtain ⟨R,hR⟩ := (cell_bounded a b).subset_closedBall 0
  exact (A.finite origin R).subset (fun p hp => ⟨hp.1,inSquare_iff.mpr (disk_in_square (hR hp.2))⟩)

def reps (A : PlanePacking) (a b : ℂ) : Finset Pt := (bounded_orbits A a b).toFinset

@[simp] theorem mem_reps : p ∈ reps A a b ↔ p ∈ A.centers ∧ p.asC ∈ cell a b :=
  (bounded_orbits A a b).mem_toFinset

def motif (A : PlanePacking) (a b : ℂ) : Set ℂ :=
  ⋃ p ∈ reps A a b, closedCopy (A.mark p) p

theorem motif_compact (A : PlanePacking) (a b : ℂ) : IsCompact (motif A a b) :=
  (reps A a b).isCompact_biUnion (fun _ _ => (body_closedCopy _ _).compact)

theorem copies_aedisjoint (hp : p ∈ A.centers) (hq : q ∈ A.centers) (hne : p ≠ q) :
    AEDisjoint volume (closedCopy (A.mark p) p) (closedCopy (A.mark q) q) := by
  apply (body_closedCopy _ _).aedisjoint (body_closedCopy _ _)
  rw [← openCopy_interior,← openCopy_interior]
  exact disjoint_left.mpr (fun z hz hz' => A.clear p hp q hq hne (toPt z) hz hz')

theorem motif_area (A : PlanePacking) (a b : ℂ) :
    Pessimal.area (motif A a b) = (reps A a b).card * (7*u*v) := by
  unfold Pessimal.area motif
  rw [measureReal_biUnion_finset₀
    (fun _ hp _ hq hne => copies_aedisjoint (mem_reps.mp hp).1 (mem_reps.mp hq).1 hne)
    (fun _ _ => (body_closedCopy _ _).compact.measurableSet.nullMeasurableSet)
    (fun _ _ => (body_closedCopy _ _).compact.measure_ne_top)]
  simp only [Measure.real,fun p => (copy_volumes (A.mark p) p).2,
    ENNReal.toReal_ofReal polygon_area_pos.le,Finset.sum_const,nsmul_eq_mul]

namespace Periods

theorem reduced (h : Periods A a b) (hp : p ∈ A.centers) :
    Seven.reduced h.indep p ∈ reps A a b :=
  mem_reps.mpr ⟨h.mem _ _ hp,reduced_mem _ _⟩

theorem translate_motif (h : Periods A a b) (n : ℤ × ℤ) :
    translate (periodVec a b n) (motif A a b) =
      ⋃ p ∈ reps A a b, closedCopy (A.mark (liftPt a b n p)) (liftPt a b n p) := by
  have he (p : Pt) : translate (periodVec a b n) (closedCopy (A.mark p) p) =
      closedCopy (A.mark (liftPt a b n p)) (liftPt a b n p) := by
    rw [h.mark,translate_closedCopy]
    rfl
  simp only [motif,translate,image_iUnion]
  simp only [translate] at he
  simp only [he]

theorem covered (h : Periods A a b) : A.covered = periodicSet a b (motif A a b) := by
  ext z
  simp only [PlanePacking.covered,periodicSet,h.translate_motif,mem_iUnion]
  constructor
  · rintro ⟨p,hp,hz⟩
    exact ⟨cellIndex h.indep p.asC,_,h.reduced hp,by rwa [lift_reduced]⟩
  · rintro ⟨n,p,hp,hz⟩
    exact ⟨_,h.mem _ _ (mem_reps.mp hp).1,hz⟩


private theorem null_patch {T : Finset Pt} {U : Pt → Set ℂ} {B : Set ℂ}
    (h : ∀ p ∈ T, AEDisjoint volume (U p) B) : AEDisjoint volume (⋃ p ∈ T, U p) B := by
  unfold AEDisjoint
  simp only [iUnion_inter]
  exact (measure_biUnion_null_iff T.finite_toSet.countable).mpr h

theorem clear (h : Periods A a b) : PeriodicClear a b (motif A a b) := by
  intro n m hne
  rw [h.translate_motif,h.translate_motif]
  apply null_patch
  intro p hp
  apply AEDisjoint.symm
  apply null_patch
  intro q hq
  obtain ⟨hp,hc⟩ := mem_reps.mp hp
  obtain ⟨hq,hd⟩ := mem_reps.mp hq
  exact copies_aedisjoint (h.mem _ _ hq) (h.mem _ _ hp)
    (fun e => hne (liftPt_unique h.indep hc hd e.symm).1)

theorem density_limit (h : Periods A a b) (c : ℝ → ℂ) :
    Tendsto (fun R => fraction A.covered (c R) R) atTop
      (𝓝 ((reps A a b).card * (7*u*v) / |det a b|)) := by
  rw [h.covered,← motif_area]
  have hp := motif_compact A a b
  exact periodic_density h.indep h.clear hp.measurableSet hp.isBounded c

theorem quotient (h : Periods A a b) (c : ℝ → ℂ) :
    Pessimal.densityOf (copies A) c = (reps A a b).card * (7*u*v) / |det a b| := by
  rw [Pessimal.densityOf,copies_sUnion]
  exact (h.density_limit c).limsup_eq

theorem optimal_count (h : Periods A a b) {c : ℝ → ℂ}
    (hd : Pessimal.densityOf (copies A) c = density) :
    (reps A a b).card * (2*critical) = |det a b| := by
  rw [h.quotient,← density_eq,div_eq_div_iff (abs_pos.mpr h.indep).ne'
    (mul_pos (by norm_num) critical_pos).ne'] at hd
  apply mul_left_cancel₀ polygon_area_pos.ne'
  linarith

end Periods

def sqPeriods (h : det a b ≠ 0) (R : ℝ) : Finset (ℤ × ℤ) :=
  (periods h 0 (2*R)).filter fun n => periodVec a b n ∈ square 0 R

@[simp] theorem mem_sqPeriods (h : det a b ≠ 0) {n : ℤ × ℤ} :
    n ∈ sqPeriods h R ↔ periodVec a b n ∈ square 0 R := by
  rw [sqPeriods,Finset.mem_filter,mem_periods]
  exact ⟨And.right,fun hn => ⟨square_dist hn,hn⟩⟩

theorem sqPeriods_count (h : det a b ≠ 0) (hc : cell a b ⊆ square 0 D)
    (hr : D ≤ R) :
    4 * (R-D)^2 ≤ (sqPeriods h R).card * |det a b| := by
  have hs : square 0 (R-D) ⊆ patch a b (cell a b) (sqPeriods h R) := by
    intro z hz
    let n := cellIndex h z
    have hn : z ∈ translate (periodVec a b n) (cell a b) :=
      (mem_translate_cell_iff h).mpr rfl
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨?_,hn⟩⟩
    rw [mem_sqPeriods]
    obtain ⟨u,hu,he⟩ := hn
    have hu' : -u ∈ square 0 D := by
      simpa [square_zero_mem_iff] using hc hu
    have hi := square_add hz hu'
    rwa [sub_add_cancel,← he,add_neg_cancel_right] at hi
  have hf : volume (patch a b (cell a b) (sqPeriods h R)) ≠ ⊤ :=
    (measure_biUnion_lt_top (sqPeriods h R).finite_toSet (fun i _ => by
      rw [volume_translate]; exact (cell_bounded a b).measure_lt_top)).ne
  rw [← patch_cell_area h]
  have he : Pessimal.area (square 0 (R-D)) = 4 * (R-D)^2 := by
    rw [Pessimal.area,Measure.real,square_volume _ (sub_nonneg.mpr hr),
      ENNReal.toReal_ofReal (by positivity)]
  exact he.symm.trans_le (measureReal_mono hs hf)


theorem Periods.count_lower (h : Periods A a b) {c : ℝ → ℂ}
    (hd : Pessimal.densityOf (copies A) c = density)
    (hc : cell a b ⊆ square 0 D) (hr : 2*D ≤ R) :
    4 * (R-2*D)^2 ≤ (A.centersIn origin R).card * (2*critical) := by
  let T := sqPeriods h.indep (R-D)
  have hcount : (T ×ˢ reps A a b).card ≤ (A.centersIn origin R).card := by
    apply Finset.card_le_card_of_injOn (fun i => liftPt a b i.1 i.2)
    · rintro ⟨n,p⟩ hip
      obtain ⟨hn,hp⟩ := Finset.mem_product.mp hip
      have hs := (mem_sqPeriods h.indep).mp hn
      obtain ⟨hp,hp'⟩ := mem_reps.mp hp
      change liftPt a b n p ∈ A.centersIn origin R
      rw [A.mem_centersIn,inSquare_iff]
      refine ⟨h.mem _ _ hp,?_⟩
      have hmem := square_add hs (hc hp')
      rw [sub_add_cancel] at hmem
      exact hmem
    · rintro ⟨n,p⟩ hi ⟨m,q⟩ hj he
      have hp := (mem_reps.mp (Finset.mem_product.mp hi).2).2
      have hq := (mem_reps.mp (Finset.mem_product.mp hj).2).2
      obtain ⟨h1,h2⟩ := liftPt_unique h.indep hp hq he
      exact Prod.ext h1 h2
  have hv := sqPeriods_count h.indep hc (show D ≤ R-D by linarith)
  rw [show R-D-D = R-2*D by ring,← h.optimal_count hd,← mul_assoc] at hv
  rw [Finset.card_product] at hcount
  exact hv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
    (mul_pos (by norm_num) critical_pos).le)

theorem Periods.nonempty (h : Periods A a b) {c : ℝ → ℂ}
    (hd : Pessimal.densityOf (copies A) c = density) : A.centers.Nonempty := by
  have hp : (reps A a b).Nonempty := by
    by_contra hn
    have he := h.optimal_count hd
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at he
    simp at he
    exact (abs_pos.mpr h.indep).ne he
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,(mem_reps.mp hp).1⟩

end
end Pessimal.Seven

