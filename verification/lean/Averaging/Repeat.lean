module

public import Averaging.Periods

@[expose] public section

/- Repetition of a finite patch, and passage to a sufficiently sparse
sublattice when inserting an additional orbit. -/
namespace Pessimal.Averaging
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K A : Set ℂ} {S T : Set (Set ℂ)} {a b : ℂ}

theorem Periods.union (hs : Periods S a b) (ht : Periods T a b) :
    Periods (S ∪ T) a b := by
  refine ⟨hs.indep,fun n => ?_⟩
  rw [IsPeriod,image_union]
  exact congrArg₂ (· ∪ ·) (hs.shift n) (ht.shift n)

def repeats (a b : ℂ) (S : Set (Set ℂ)) : Set (Set ℂ) :=
  ⋃ n, translate (periodVec a b n) '' S

theorem mem_repeats : A ∈ repeats a b S ↔
    ∃ n B, B ∈ S ∧ translate (periodVec a b n) B = A := mem_iUnion

theorem subset_repeats (a b : ℂ) (S : Set (Set ℂ)) : S ⊆ repeats a b S :=
  fun A hA => mem_repeats.mpr ⟨0,A,hA,by simp⟩

theorem repeats_union (a b : ℂ) (S : Set (Set ℂ)) :
    ⋃₀ repeats a b S = periodicSet a b (⋃₀ S) := by
  rw [repeats,sUnion_iUnion]
  simp only [sUnion_image]
  simp only [periodicSet,translate,sUnion_eq_biUnion,image_iUnion]

theorem repeats_periods (h : det a b ≠ 0) (S : Set (Set ℂ)) : Periods (repeats a b S) a b := by
  refine ⟨h,fun n => ?_⟩
  unfold IsPeriod
  ext A
  constructor
  · rintro ⟨B,hB,rfl⟩
    obtain ⟨m,C,hC,rfl⟩ := mem_repeats.mp hB
    exact mem_repeats.mpr ⟨n+m,C,hC,by rw [periodVec_add,translate_comp]⟩
  · intro hA
    obtain ⟨m,C,hC,rfl⟩ := mem_repeats.mp hA
    exact ⟨_,mem_repeats.mpr ⟨m-n,C,hC,rfl⟩,by rw [translate_comp,← periodVec_add,
      add_sub_cancel]⟩

def Separated (a b : ℂ) (A : Set ℂ) : Prop :=
  ∀ ⦃n m⦄, n ≠ m → Disjoint (translate (periodVec a b n) A) (translate (periodVec a b m) A)

theorem repeats_family (hs : Family K S) (hd : Separated a b (⋃₀ S)) :
    Family K (repeats a b S) := by
  constructor
  · intro A hA
    obtain ⟨n,B,hB,rfl⟩ := mem_repeats.mp hA
    obtain ⟨e,rfl⟩ := hs.1 _ hB
    refine ⟨e.trans (IsometryEquiv.addLeft (periodVec a b n)),?_⟩
    rw [translate,image_image]
    rfl
  · intro U hU V hV hne
    obtain ⟨n,A,hA,rfl⟩ := mem_repeats.mp hU
    obtain ⟨m,B,hB,rfl⟩ := mem_repeats.mp hV
    change Disjoint (interior (translate _ A)) (interior (translate _ B))
    by_cases he : n = m
    · subst m
      rw [interior_translate,interior_translate]
      exact disjoint_image_of_injective (add_right_injective _)
        (hs.2 hA hB (fun eq => hne (congrArg _ eq)))
    · exact (hd he).mono
        (interior_subset.trans (image_mono (subset_sUnion_of_mem hA)))
        (interior_subset.trans (image_mono (subset_sUnion_of_mem hB)))

theorem repeats_limit (h : det a b ≠ 0) (hd : Separated a b (⋃₀ S))
    (hm : MeasurableSet (⋃₀ S)) (hb : Bornology.IsBounded (⋃₀ S)) (c : ℝ → ℂ) :
    Tendsto (fun r => fraction (⋃₀ repeats a b S) (c r) r) atTop
      (𝓝 (area (⋃₀ S) / |det a b|)) := by
  rw [repeats_union]
  exact periodic_density h (fun _ _ hn => (hd hn).aedisjoint) hm hb c

/-- A lower bound on every nonzero period vector. -/
def Wide (a b : ℂ) (D : ℝ) : Prop := ∀ n : ℤ × ℤ, n ≠ 0 → D < ‖periodVec a b n‖

theorem wide_separated (hb : Bornology.IsBounded A) (hw : Wide a b (diam A)) :
    Separated a b A := by
  intro n m hne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hh := hw (n-m) (sub_ne_zero.mpr hne)
  have hu : periodVec a b n - periodVec a b m = y-x := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    exact he.symm.trans (add_comm _ _)
  rw [periodVec_sub,hu,← dist_eq_norm] at hh
  exact hh.not_ge (dist_le_diam_of_mem hb hy hx)

theorem coords_lower (h : det a b ≠ 0) {n : ℤ × ℤ} (hn : n ≠ 0) :
    1 ≤ ‖coords h (periodVec a b n)‖ := by
  rw [coords_periodVec]
  by_cases h₁ : n.1 ≠ 0
  · exact le_trans (show 1 ≤ |(n.1 : ℝ)| by exact_mod_cast Int.one_le_abs h₁)
      (Complex.abs_re_le_norm ⟨n.1,n.2⟩)
  · have h₂ : n.2 ≠ 0 := fun he => hn (Prod.ext (not_not.mp h₁) he)
    exact le_trans (show 1 ≤ |(n.2 : ℝ)| by exact_mod_cast Int.one_le_abs h₂)
      (Complex.abs_im_le_norm ⟨n.1,n.2⟩)

theorem scale_period (a b : ℂ) (t : ℝ) (n : ℤ × ℤ) :
    periodVec (t • a) (t • b) n = t • periodVec a b n := by
  rw [periodVec,periodVec,smul_add,smul_comm t,smul_comm t]

/-- Pass to integer multiples of the same two periods. The threshold D
can be chosen larger than both the body diameter and any desired cutoff. -/
theorem Periods.sparse (h : Periods S a b) (D : ℝ) :
    ∃ k : ℕ, 0 < k ∧ Periods S ((k : ℝ) • a) ((k : ℝ) • b) ∧
      Wide ((k : ℝ) • a) ((k : ℝ) • b) D := by
  let f := (coords h.indep).toContinuousLinearMap
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (‖f‖ * D))
  have hk' : 0 < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have h₁ : IsPeriod S a := by simpa [periodVec] using h.shift (1,0)
  have h₂ : IsPeriod S b := by simpa [periodVec] using h.shift (0,1)
  refine ⟨k,by exact_mod_cast hk',?_,?_⟩
  · have hdet : det ((k:ℝ) • a) ((k:ℝ) • b) = (k:ℝ)^2 * det a b := by
      simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      ring
    have ha : IsPeriod S ((k:ℝ) • a) := by simpa using h₁.multiple k
    have hb : IsPeriod S ((k:ℝ) • b) := by simpa using h₂.multiple k
    exact ⟨by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hk'.ne') h.indep,
      fun n => (ha.multiple n.1).add (hb.multiple n.2)⟩
  · intro n hn
    have he := f.le_opNorm (periodVec ((k : ℝ) • a) ((k : ℝ) • b) n)
    have hl : (k : ℝ) ≤ ‖f (periodVec ((k : ℝ) • a) ((k : ℝ) • b) n)‖ := by
      rw [scale_period,map_smul,norm_smul,Real.norm_of_nonneg hk'.le]
      exact le_mul_of_one_le_right hk'.le (coords_lower h.indep hn)
    apply lt_of_mul_lt_mul_left _ (norm_nonneg f)
    exact ((le_max_right _ _).trans_lt hk).trans_le (hl.trans he)

end
end Pessimal.Averaging
