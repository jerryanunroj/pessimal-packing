module

public import Averaging.Copies

@[expose] public section

/- Period counts and true disk-density limits for arbitrary bodies and
arbitrary motions of the center of the observation disk. -/
namespace Pessimal.Averaging
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K A : Set ℂ} {S T : Set (Set ℂ)} {a b : ℂ}

structure Periods (S : Set (Set ℂ)) (a b : ℂ) : Prop where
  indep : det a b ≠ 0
  shift : ∀ n : ℤ × ℤ, IsPeriod S (periodVec a b n)

theorem periodic_iff : DoublyPeriodic S ↔ ∃ a b, Periods S a b := by
  constructor
  · rintro ⟨a,b,h,hp⟩
    exact ⟨a,b,h,hp⟩
  · rintro ⟨a,b,hp⟩
    exact ⟨a,b,hp.indep,hp.shift⟩

namespace Periods

theorem periodic (h : Periods S a b) : DoublyPeriodic S := periodic_iff.mpr ⟨a,b,h⟩

theorem mem (h : Periods S a b) (n : ℤ × ℤ) (ha : A ∈ S) :
    translate (periodVec a b n) A ∈ S := by
  rw [← show translate (periodVec a b n) '' S = S from h.shift n]
  exact mem_image_of_mem _ ha

theorem point (h : Periods S a b) (n : ℤ × ℤ) {z : ℂ} (hz : z ∈ ⋃₀ S) :
    periodVec a b n + z ∈ ⋃₀ S := by
  obtain ⟨A,hA,hz⟩ := hz
  exact ⟨_,h.mem n hA,⟨z,hz,rfl⟩⟩

theorem reduce (h : Periods S a b) (hK : Body K) (hs : Family K S) (ha : A ∈ S) :
    ∃ n B, B ∈ representatives S a b ∧ translate (periodVec a b n) B = A := by
  obtain ⟨x,hx⟩ := mark_exists (member_body hK hs ha)
  let n := cellIndex h.indep x
  let u := periodVec a b n
  have hu : -u+x ∈ cell a b := by
    obtain ⟨y,hy,e⟩ := (mem_translate_cell_iff h.indep (z := x) (n := n)).mpr rfl
    change u + y = x at e
    rw [show -u+x = y by rw [← e,neg_add_cancel_left]]
    exact hy
  have he : periodVec a b (-n) = -u := by
    simpa [u] using periodVec_sub a b 0 n
  refine ⟨n,translate (-u) A,⟨by rw [← he]; exact h.mem _ ha,-u+x,hu,hx.shift _⟩,?_⟩
  rw [translate_comp,show periodVec a b n + -u = 0 from add_neg_cancel u,translate_zero]

theorem orbit (h : Periods S a b) (hK : Body K) (hs : Family K S) :
    ⋃₀ S = periodicSet a b (⋃₀ representatives S a b) := by
  ext z
  constructor
  · rintro ⟨A,hA,hz⟩
    obtain ⟨n,B,hB,rfl⟩ := h.reduce hK hs hA
    obtain ⟨x,hx,rfl⟩ := hz
    exact mem_iUnion.mpr ⟨n,x,⟨B,hB,hx⟩,rfl⟩
  · intro hz
    obtain ⟨n,x,⟨B,hB,hx⟩,rfl⟩ := mem_iUnion.mp hz
    exact h.point n ⟨B,hB.1,hx⟩

private theorem disjoint_union {U : Set (Set ℂ)} {B : Set ℂ} {x : ℂ}
    (hf : U.Finite) (hd : ∀ A ∈ U, AEDisjoint volume (translate x A) B) :
    AEDisjoint volume (translate x (⋃₀ U)) B := by
  simp only [AEDisjoint,translate,sUnion_eq_biUnion,image_iUnion,iUnion_inter]
  exact (measure_biUnion_null_iff hf.countable).mpr hd

theorem clear (h : Periods S a b) (hK : Body K) (hs : Family K S) :
    PeriodicClear a b (⋃₀ representatives S a b) := by
  have hf := finite_representatives hK hs a b
  intro n m hnm
  apply disjoint_union hf
  intro A hA
  apply AEDisjoint.symm
  apply disjoint_union hf
  intro B hB
  exact copies_disjoint hK hs (h.mem m hB.1) (h.mem n hA.1)
    (fun e => hnm (mark_unique h.indep hA hB e.symm).1)

/-- The covered fraction tends to N times the body area over the area
of a period parallelogram. The copies can have unrelated orientations. -/
theorem density_limit (h : Periods S a b) (hK : Body K) (hs : Family K S) (c : ℝ → ℂ) :
    Tendsto (fun r => fraction (⋃₀ S) (c r) r) atTop
      (𝓝 (count S a b * area K / |det a b|)) := by
  have hf := finite_representatives hK hs a b
  have hp := hf.isCompact_sUnion (fun _ ha => (member_body hK hs ha.1).compact)
  rw [h.orbit hK hs,count,← finite_area hK hs hf (fun _ ha => ha.1)]
  exact periodic_density h.indep (h.clear hK hs) hp.measurableSet hp.isBounded c

theorem density (h : Periods S a b) (hK : Body K) (hs : Family K S) (c : ℝ → ℂ) :
    densityOf S c = count S a b * area K / |det a b| :=
  (h.density_limit hK hs c).limsup_eq

theorem cell_covered (h : Periods S a b) :
    ⋃₀ S = periodicSet a b ((⋃₀ S) ∩ cell a b) := by
  ext z
  constructor
  · intro hz
    let n := cellIndex h.indep z
    obtain ⟨x,hx,he⟩ := (mem_translate_cell_iff h.indep (n := n) (z := z)).mpr rfl
    refine mem_iUnion.mpr ⟨n,x,⟨?_,hx⟩,he⟩
    have hv : periodVec a b (-n) = -periodVec a b n := by
      simpa using periodVec_sub a b 0 n
    have hp := h.point (-n) hz
    rwa [hv,← he,neg_add_cancel_left] at hp
  · intro hz
    obtain ⟨n,x,⟨hx,_⟩,rfl⟩ := mem_iUnion.mp hz
    exact h.point _ hx

/-- The same limiting fraction equals the occupied fraction of one
half-open cell, even when whole copies cross the boundary of that cell. -/
theorem cell_density (h : Periods S a b) (hK : Body K) (hs : Family K S) (c : ℝ → ℂ) :
    densityOf S c = area ((⋃₀ S) ∩ cell a b) / area (cell a b) := by
  have hc : PeriodicClear a b ((⋃₀ S) ∩ cell a b) := by
    intro n m hne
    exact ((translated_cells_disjoint h.indep hne).mono
      (image_mono inter_subset_right) (image_mono inter_subset_right)).aedisjoint
  have hm := (hs.closed_union hK).measurableSet.inter (cell_measurable h.indep)
  have hb := (cell_bounded a b).subset (inter_subset_right (s := ⋃₀ S))
  rw [densityOf,cell_area]
  conv_lhs => rw [h.cell_covered]
  exact (periodic_density h.indep hc hm hb c).limsup_eq

theorem count_lt (h : Periods S a b) (hK : Body K) (ht : Family K T)
    (htp : Periods T a b) (hs : S ⊂ T) : count S a b < count T a b := by
  apply ncard_lt_ncard _ (finite_representatives hK ht a b)
  refine ⟨fun _ hA => ⟨hs.1 hA.1,hA.2⟩,?_⟩
  intro hn
  apply hs.2
  intro A hA
  obtain ⟨n,B,hB,rfl⟩ := htp.reduce hK ht hA
  exact h.mem n (hn hB).1

theorem density_lt (h : Periods S a b) (hK : Body K) (hs : Family K S) (ht : Family K T)
    (htp : Periods T a b) (hst : S ⊂ T) (c : ℝ → ℂ) : densityOf S c < densityOf T c := by
  rw [h.density hK hs,htp.density hK ht]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast h.count_lt hK ht htp hst) (area_pos hK))
    (abs_pos.mpr h.indep)

theorem count_bound (h : Periods S a b) (hK : Body K) (hs : Family K S) :
    (count S a b : ℝ) ≤ |det a b| / area K := by
  have hv := densityOf_le_one S (fun _ => 0)
  rw [h.density hK hs,div_le_iff₀ (abs_pos.mpr h.indep),one_mul] at hv
  exact (le_div_iff₀ (area_pos hK)).mpr hv

end Periods

theorem density_limit (hK : Body K) (hs : Family K S) (h : DoublyPeriodic S)
    (c c' : ℝ → ℂ) :
    Tendsto (fun r => fraction (⋃₀ S) (c r) r) atTop (𝓝 (densityOf S c')) := by
  obtain ⟨a,b,h⟩ := periodic_iff.mp h
  rw [h.density hK hs]
  exact h.density_limit hK hs c

end
end Pessimal.Averaging
