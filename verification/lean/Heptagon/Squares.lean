module

public import Heptagon.Hull

@[expose] public section

namespace Heptagon
noncomputable section
open MeasureTheory

def square (c : ℂ) (R : ℝ) : Set ℂ :=
  {z | |z.re-c.re| ≤ R ∧ |z.im-c.im| ≤ R}

variable {a b c z : ℂ} {R S : ℝ} {p : Pt}

theorem square_symm (h : z ∈ square c R) : c ∈ square z R := by
  exact ⟨(abs_sub_comm _ _).trans_le h.1,(abs_sub_comm _ _).trans_le h.2⟩

theorem square_chain (h : a ∈ square b R) (g : b ∈ square c S) : a ∈ square c (R+S) :=
  ⟨(abs_sub_le _ _ _).trans (add_le_add h.1 g.1),
    (abs_sub_le _ _ _).trans (add_le_add h.2 g.2)⟩

theorem square_dist (h : z ∈ square c R) : dist z c ≤ 2*R := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  linarith [h.1,h.2]

theorem disk_in_square : Metric.closedBall c R ⊆ square c R := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  exact ⟨(Complex.abs_re_le_norm _).trans hz,(Complex.abs_im_le_norm _).trans hz⟩

theorem measurable_square (c : ℂ) (R : ℝ) : MeasurableSet (square c R) := by
  exact (measurableSet_le (f:=fun z : ℂ => |z.re-c.re|) (g:=fun _ => R)
    (by fun_prop) measurable_const).inter
      (measurableSet_le (f:=fun z : ℂ => |z.im-c.im|) (g:=fun _ => R)
        (by fun_prop) measurable_const)

theorem square_volume (c : ℂ) (hr : 0 ≤ R) : volume (square c R) = ENNReal.ofReal (4*R^2) := by
  let T := Set.Icc (c.re-R) (c.re+R) ×ˢ Set.Icc (c.im-R) (c.im+R)
  have mt : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have eq : square c R = Complex.measurableEquivRealProd ⁻¹' T := by
    ext z
    simp only [square,Set.mem_ofPred,abs_le,T,Set.mem_preimage,Set.mem_prod,Set.mem_Icc,
      Complex.measurableEquivRealProd_apply]
    constructor
    · rintro ⟨⟨_,_⟩,_,_⟩
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨⟨_,_⟩,_,_⟩
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rw [eq,Complex.volume_preserving_equiv_real_prod.measure_preimage mt.nullMeasurableSet,
    Measure.volume_eq_prod]
  unfold T
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

namespace PlanePacking
variable (A : PlanePacking)

def covered : Set ℂ := ⋃ p ∈ A.centers, closedCopy (A.mark p) p

theorem countable : A.centers.Countable := by
  have sub : A.centers ⊆ ⋃ n : ℕ, {p ∈ A.centers | InSquare n (shift ⟨0,0⟩ p)} := by
    intro p hp
    let n := ⌈max |p.x| |p.y|⌉₊
    have lo : max |p.x| |p.y| ≤ n := Nat.le_ceil _
    refine Set.mem_iUnion.mpr ⟨n,hp,?_,?_⟩
    · simpa [shift] using (le_max_left _ _).trans lo
    · simpa [shift] using (le_max_right _ _).trans lo
  exact (Set.countable_iUnion (fun n => (A.finite _ _).countable)).mono sub

theorem covered_measurable : MeasurableSet A.covered :=
  MeasurableSet.biUnion A.countable (fun _ _ => (closedCopy_isClosed _ _).measurableSet)

theorem open_disjoint {P : Finset Pt} (sub : (P : Set Pt) ⊆ A.centers) :
    (P : Set Pt).PairwiseDisjoint (fun p => openCopy (A.mark p) p) := by
  intro p hp q hq hn
  exact Set.disjoint_left.mpr fun _ a b => A.clear p (sub hp) q (sub hq) hn _ a b

theorem covered_upper (c : ℂ) (hr : 0 ≤ R) :
    volume (A.covered ∩ square c R) ≤ ENNReal.ofReal (4*(R+5)^2*density) := by
  let P := A.centersIn (toPt c) (R+1)
  have inc : A.covered ∩ square c R ⊆ ⋃ p ∈ P, closedCopy (A.mark p) p := by
    rintro z ⟨hz,hs⟩
    obtain ⟨p,hp,ez⟩ := Set.mem_iUnion₂.mp hz
    have near : p.asC ∈ square c (R+1) := by
      have hv := square_chain (square_symm (disk_in_square (copy_disk _ _ ez))) hs
      rwa [add_comm] at hv
    exact Set.mem_iUnion₂.mpr ⟨p,A.mem_centersIn.mpr ⟨hp,near⟩,ez⟩
  apply le_trans ((measure_mono inc).trans (measure_biUnion_finset_le _ _)) _
  simp only [fun p => (copy_volumes (A.mark p) p).2,Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have up := A.window_bound (toPt c) (R:=R+1) (by linarith)
  rw [show R+1+4 = R+5 by ring] at up
  exact up

end PlanePacking

theorem covered_lower (c : ℂ) (hr : 3 ≤ R) :
    ENNReal.ofReal (4*(R-3)^2*density) ≤ volume (attaining.covered ∩ square c R) := by
  let P := attaining.centersIn (toPt c) (R-1)
  have sub : (P : Set Pt) ⊆ attaining.centers := fun _ hp => (attaining.mem_centersIn.mp hp).1
  have inc : (⋃ p ∈ P, openCopy (attaining.mark p) p) ⊆ attaining.covered ∩ square c R := by
    intro z hz
    obtain ⟨p,hp,ez⟩ := Set.mem_iUnion₂.mp hz
    have h := copy_subset _ _ ez
    have cen : p.asC ∈ square c (R-1) := (attaining.mem_centersIn.mp hp).2
    have near := square_chain (disk_in_square (copy_disk _ _ h)) cen
    rw [show 1+(R-1) = R by ring] at near
    exact ⟨Set.mem_iUnion₂.mpr ⟨p,sub hp,h⟩,near⟩
  apply le_trans _ (measure_mono inc)
  rw [measure_biUnion_finset (attaining.open_disjoint sub)
    (fun _ _ => (openCopy_isOpen _ _).measurableSet)]
  simp only [fun p => (copy_volumes (attaining.mark p) p).1,Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold P
  rw [attaining_window]
  have lo := square_lower (toPt c) (R:=R-1) (by linarith)
  rw [show R-1-2 = R-3 by ring] at lo
  exact lo

end
end Heptagon
