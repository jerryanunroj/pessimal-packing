module

public import Packing.Family

@[expose] public section

/- A fundamental domain, exact finite patch areas and disk comparisons.
The two period vectors need not be orthogonal. -/
namespace Pessimal
noncomputable section
open Set Metric MeasureTheory

variable {a b c z : ℂ} {n m : ℤ × ℤ} {P : Set ℂ} {D R : ℝ}

/-- Recover the coordinates in the basis of periods. -/
def coords (h : det a b ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ((columns a b).equivOfDetNeZero (by rwa [columns_det])).toContinuousLinearEquiv.symm

theorem coords_columns (h : det a b ≠ 0) (u : ℂ) :
    coords h (columns a b u) = u := (coords h).apply_symm_apply u

theorem columns_coords (h : det a b ≠ 0) (z : ℂ) :
    columns a b (coords h z) = z := (coords h).symm_apply_apply z

theorem coords_periodVec (h : det a b ≠ 0) (n : ℤ × ℤ) :
    coords h (periodVec a b n) = ⟨n.1,n.2⟩ := coords_columns h ⟨n.1,n.2⟩

theorem cell_measurable (h : det a b ≠ 0) : MeasurableSet (cell a b) := by
  rw [cell_eq_image]
  have hu : MeasurableSet unitCell :=
    (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable
  exact (coords h).symm.toHomeomorph.measurableEmbedding.measurableSet_image' hu

theorem cell_bounded (a b : ℂ) : Bornology.IsBounded (cell a b) := by
  apply (isBounded_closedBall (x := (0:ℂ)) (r := ‖a‖ + ‖b‖)).subset
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2.le
  · rw [norm_smul, Real.norm_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2.le

def cellIndex (h : det a b ≠ 0) (z : ℂ) : ℤ × ℤ :=
  (⌊(coords h z).re⌋,⌊(coords h z).im⌋)

theorem mem_translate_cell_iff (h : det a b ≠ 0) :
    z ∈ translate (periodVec a b n) (cell a b) ↔ cellIndex h z = n := by
  rw [cell_eq_image]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := mem_unitCell.mp hu
    unfold cellIndex
    rw [map_add,coords_periodVec,coords_columns]
    apply Prod.ext
    · exact Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right hx,add_lt_add_right hx' _⟩
    · exact Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right hy,add_lt_add_right hy' _⟩
  · rintro rfl
    let u := z - periodVec a b (cellIndex h z)
    refine ⟨u,⟨coords h u,?_,columns_coords h u⟩,by unfold u; exact add_sub_cancel _ _⟩
    unfold u
    rw [map_sub,coords_periodVec]
    have hs (x : ℝ) : x - ⌊x⌋ ∈ Ico (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩
    exact mem_unitCell.mpr ⟨hs _,hs _⟩

theorem translated_cells_disjoint (h : det a b ≠ 0) (hne : n ≠ m) :
    Disjoint (translate (periodVec a b n) (cell a b))
      (translate (periodVec a b m) (cell a b)) := by
  apply disjoint_left.mpr
  intro z hz hz'
  exact hne (((mem_translate_cell_iff h).mp hz).symm.trans ((mem_translate_cell_iff h).mp hz'))

theorem finite_periods (h : det a b ≠ 0) (c : ℂ) (R : ℝ) :
    {n | periodVec a b n ∈ closedBall c R}.Finite := by
  obtain ⟨M,hm⟩ := ((isCompact_closedBall c R).image (coords h).continuous).isBounded.subset_closedBall 0
  have hf := finite_Icc ⌈-M⌉ ⌊M⌋
  apply (hf.prod hf).subset
  intro n hn
  have hb := hm (mem_image_of_mem _ hn)
  rw [mem_closedBall,dist_zero_right,coords_periodVec] at hb
  have hx : |(n.1 : ℝ)| ≤ M := (Complex.abs_re_le_norm _).trans hb
  have hy : |(n.2 : ℝ)| ≤ M := (Complex.abs_im_le_norm _).trans hb
  exact ⟨⟨Int.ceil_le.mpr (abs_le.mp hx).1,Int.le_floor.mpr (abs_le.mp hx).2⟩,
    Int.ceil_le.mpr (abs_le.mp hy).1,Int.le_floor.mpr (abs_le.mp hy).2⟩

def periods (h : det a b ≠ 0) (c : ℂ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (finite_periods h c R).toFinset

@[simp] theorem mem_periods (h : det a b ≠ 0) :
    n ∈ periods h c R ↔ dist (periodVec a b n) c ≤ R :=
  (finite_periods h c R).mem_toFinset

def periodicSet (a b : ℂ) (P : Set ℂ) : Set ℂ := ⋃ n, translate (periodVec a b n) P

theorem periodic_cell_univ (h : det a b ≠ 0) : periodicSet a b (cell a b) = univ :=
  eq_univ_of_forall fun z => mem_iUnion.mpr ⟨cellIndex h z,(mem_translate_cell_iff h).mpr rfl⟩

def patch (a b : ℂ) (P : Set ℂ) (T : Finset (ℤ × ℤ)) : Set ℂ :=
  ⋃ n ∈ T, translate (periodVec a b n) P

def PeriodicClear (a b : ℂ) (P : Set ℂ) : Prop :=
  ∀ ⦃n m⦄, n ≠ m → AEDisjoint volume (translate (periodVec a b n) P)
    (translate (periodVec a b m) P)


theorem patch_area (hd : PeriodicClear a b P) (hm : MeasurableSet P)
    (hb : Bornology.IsBounded P) (T : Finset (ℤ × ℤ)) :
    area (patch a b P T) = T.card * area P := by
  have hf : volume P ≠ ⊤ := hb.measure_lt_top.ne
  unfold area patch
  rw [measureReal_biUnion_finset₀ (fun _ _ _ _ he => hd he)
    (fun _ _ => (translate_measurable _ hm).nullMeasurableSet)
    (fun _ _ => by rw [volume_translate]; exact hf)]
  simp [Measure.real]

theorem patch_cell_area (h : det a b ≠ 0) (T : Finset (ℤ × ℤ)) :
    area (patch a b (cell a b) T) = T.card * |det a b| := by
  rw [patch_area (fun _ _ he => (translated_cells_disjoint h he).aedisjoint)
    (cell_measurable h) (cell_bounded a b),cell_area]

theorem patch_mem_disk (h : det a b ≠ 0) (hp : P ⊆ closedBall 0 D) :
    patch a b P (periods h c R) ⊆ periodicSet a b P ∩ closedBall c (R+D) := by
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  obtain ⟨hn',hz'⟩ := mem_iUnion.mp hn
  refine ⟨mem_iUnion.mpr ⟨n,hz'⟩,?_⟩
  obtain ⟨u,hu,rfl⟩ := hz'
  rw [mem_closedBall,add_comm R]
  refine (dist_triangle _ (periodVec a b n) _).trans (add_le_add ?_ ((mem_periods h).mp hn'))
  simpa using (mem_closedBall.mp (hp hu))

theorem disk_mem_patch (h : det a b ≠ 0) (hp : P ⊆ closedBall 0 D) :
    periodicSet a b P ∩ closedBall c R ⊆ patch a b P (periods h c (R+D)) := by
  rintro z ⟨hz,hz'⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨?_,hn⟩⟩
  obtain ⟨u,hu,rfl⟩ := hn
  rw [mem_periods,add_comm R]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (mem_closedBall.mp hz'))
  rw [dist_comm]
  simpa using (mem_closedBall.mp (hp hu))

theorem periodic_area_upper (h : det a b ≠ 0) (hd : PeriodicClear a b P)
    (hm : MeasurableSet P) (hp : P ⊆ closedBall 0 D) (hc : cell a b ⊆ closedBall 0 D)
    (c : ℂ) (R : ℝ) :
    area (periodicSet a b P ∩ closedBall c R) ≤
      area (closedBall c (R+D+D)) * (area P / |det a b|) := by
  let T := periods h c (R+D)
  have hp' := patch_mem_disk (c := c) (R := R+D) h hp
  have hc' := patch_mem_disk (c := c) (R := R+D) h hc
  have hf := (isCompact_closedBall c (R+D+D)).measure_ne_top (μ := volume)
  have hbound : area (patch a b (cell a b) T) ≤ area (closedBall c (R+D+D)) :=
    measureReal_mono (hc'.trans inter_subset_right) hf
  rw [patch_cell_area h] at hbound
  have hdet := abs_pos.mpr h
  calc
    _ ≤ area (patch a b P T) := measureReal_mono (disk_mem_patch h hp)
          (measure_ne_top_of_subset (hp'.trans inter_subset_right) hf)
    _ = (T.card * |det a b|) * (area P / |det a b|) := by
      rw [patch_area hd hm (isBounded_closedBall.subset hp),mul_assoc,mul_div_cancel₀ _ hdet.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (div_nonneg measureReal_nonneg hdet.le)

theorem periodic_area_lower (h : det a b ≠ 0) (hd : PeriodicClear a b P)
    (hm : MeasurableSet P) (hp : P ⊆ closedBall 0 D) (hc : cell a b ⊆ closedBall 0 D)
    (c : ℂ) (R : ℝ) :
    area (closedBall c (R-D-D)) * (area P / |det a b|) ≤
      area (periodicSet a b P ∩ closedBall c R) := by
  let T := periods h c (R-D)
  have hp' := patch_mem_disk (c := c) (R := R-D) h hp
  have hc' := patch_mem_disk (c := c) (R := R-D) h hc
  have he := disk_mem_patch (c := c) (R := R-D-D) h hc
  rw [periodic_cell_univ h,univ_inter, sub_add_cancel] at he
  rw [sub_add_cancel] at hp' hc'
  have hf := (isCompact_closedBall c R).measure_ne_top (μ := volume)
  have hbound : area (closedBall c (R-D-D)) ≤ area (patch a b (cell a b) T) :=
    measureReal_mono he (measure_ne_top_of_subset (hc'.trans inter_subset_right) hf)
  rw [patch_cell_area h] at hbound
  have hdet := abs_pos.mpr h
  calc
    _ ≤ (T.card * |det a b|) * (area P / |det a b|) :=
      mul_le_mul_of_nonneg_right hbound (div_nonneg measureReal_nonneg hdet.le)
    _ = area (patch a b P T) := by
      rw [patch_area hd hm (isBounded_closedBall.subset hp),mul_assoc,mul_div_cancel₀ _ hdet.ne']
    _ ≤ _ := measureReal_mono hp' (measure_ne_top_of_subset inter_subset_right hf)

end
end Pessimal

