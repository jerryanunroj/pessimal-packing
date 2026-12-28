module

public import Packing.Tiling
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/- Area of a periodic dissection. Cut every translated piece at one
fundamental cell and unfold the countable sum by translation. -/
namespace Pessimal.Averaging.H7.PeriodicArea
noncomputable section
open Set Filter Topology MeasureTheory Metric

variable {a b : ℂ} {U V : Set ℂ}

theorem periodic_closed (hp : det a b ≠ 0) (hc : IsCompact U) :
    IsClosed (periodicSet a b U) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  have hfin : LocallyFinite (fun n => translate (periodVec a b n) U) := by
    intro z
    refine ⟨closedBall z 1,closedBall_mem_nhds z zero_lt_one,
      (finite_periods hp z (R+1)).subset ?_⟩
    rintro k ⟨_,⟨u,hu,rfl⟩,hx⟩
    apply mem_closedBall.mpr
    apply (dist_triangle _ (periodVec a b k + u) _).trans
    apply add_le_add _ (mem_closedBall.mp hx)
    rw [dist_comm]
    simpa using mem_closedBall.mp (hR hu)
  exact hfin.isClosed_iUnion (fun _ => (hc.image (by fun_prop)).isClosed)

/-- A nonempty periodic collection with no exposed open edge covers
the plane away from a countable exceptional set. -/
theorem connected_cover (hc : IsClosed U) (hv : V.Countable)
    (hi : ∀ x ∈ U, x ∉ V → x ∈ interior U) (hp : 0 < volume U) :
    ∀ᵐ x : ℂ ∂volume, x ∈ U := by
  have hn : ¬ U ⊆ V := fun hs => hp.ne' (measure_mono_null hs (hv.measure_zero volume))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  have hl : Vᶜ ⊆ interior U ∪ Uᶜ := by
    intro w hw
    by_cases hh : w ∈ U
    · exact Or.inl (hi w hh hw)
    · exact Or.inr hh
  have hcon := hv.isConnected_compl_of_one_lt_rank (by simp)
  apply ae_iff.mpr
  apply measure_mono_null _ (hv.measure_zero volume)
  intro y hy
  by_contra hy'
  obtain ⟨z,_,hz,hz'⟩ := hcon.2 _ _ isOpen_interior hc.isOpen_compl hl
    ⟨x,hx',hi x hx hx'⟩ ⟨y,hy',hy⟩
  exact hz' (interior_subset hz)

private theorem shift_inter (w : ℂ) (P Q : Set ℂ) :
    translate w (P ∩ Q) = translate w P ∩ translate w Q :=
  image_inter (fun _ _ he => add_left_cancel he)

private theorem cut_sum (hp : det a b ≠ 0) (hm : MeasurableSet U) :
    ∑' k, volume (cell a b ∩ translate (periodVec a b k) U) = volume U := by
  let W (k : ℤ × ℤ) := translate (periodVec a b (-k)) (cell a b) ∩ U
  have hw (k : ℤ × ℤ) : volume (cell a b ∩ translate (periodVec a b k) U) = volume (W k) := by
    rw [← volume_translate (periodVec a b (-k)),shift_inter,translate_comp,
      ← periodVec_add,neg_add_cancel,periodVec_zero,translate_zero]
  have hd : Pairwise (Function.onFun Disjoint W) := by
    intro k m he
    exact (translated_cells_disjoint hp (neg_injective.ne he)).mono inter_subset_left inter_subset_left
  have he : (⋃ k, W k) = U := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro z hz
    exact mem_iUnion.mpr ⟨-cellIndex hp z,(mem_translate_cell_iff hp).mpr (by simp),hz⟩
  have hW : ∀ k, MeasurableSet (W k) :=
    fun _ => (translate_measurable _ (cell_measurable hp)).inter hm
  simp_rw [hw]
  rw [← measure_iUnion hd hW,he]

theorem sum_eq {ι : Type*} [Fintype ι] {S : ι → Set ℂ}
    (hp : det a b ≠ 0) (hm : ∀ i, MeasurableSet (S i)) (hf : ∀ i, volume (S i) ≠ ⊤)
    (hsep : ∀ i j k m, ∀ x ∈ translate (periodVec a b k) (S i),
      x ∈ translate (periodVec a b m) (S j) → i = j ∧ k = m)
    (hall : ∀ᵐ x : ℂ ∂volume, ∃ i k, x ∈ translate (periodVec a b k) (S i)) :
    ∑ i, area (S i) = |det a b| := by
  let B (i : ι) (k : ℤ × ℤ) := cell a b ∩ translate (periodVec a b k) (S i)
  let P (e : ι × ℤ × ℤ) := B e.1 e.2
  have hd : Pairwise (Function.onFun Disjoint P) := by
    intro e f hne
    refine disjoint_left.mpr fun x he hf => ?_
    obtain ⟨h1,h2⟩ := hsep _ _ _ _ x he.2 hf.2
    exact hne (Prod.ext h1 h2)
  have hM (e) : MeasurableSet (P e) :=
    (cell_measurable hp).inter (translate_measurable _ (hm _))
  have he : cell a b =ᵐ[volume] ⋃ e, P e := by
    filter_upwards [hall] with x hx
    obtain ⟨i,k,hx⟩ := hx
    exact ⟨fun hy => mem_iUnion.mpr ⟨(i,k),hy,hx⟩,fun hy => (iUnion_subset
      (fun e => (inter_subset_left : P e ⊆ cell a b))) hy⟩
  have hv : volume (cell a b) = ∑ i, volume (S i) := by
    rw [measure_congr he,measure_iUnion hd hM]
    change ∑' e : ι × ℤ × ℤ, volume (B e.1 e.2) = _
    rw [tsum_prod (f := fun i k => volume (B i k)),tsum_fintype]
    exact Finset.sum_congr rfl (fun i _ => cut_sum hp (hm i))
  rw [← cell_area]
  unfold area Measure.real
  rw [hv,ENNReal.toReal_sum (fun i _ => hf i)]

end
end Pessimal.Averaging.H7.PeriodicArea
