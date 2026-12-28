module

public import Packing.SectionBranches
public import Packing.Extrema

@[expose] public section

namespace Pessimal.Horizontal
noncomputable section
open Set Filter Topology Metric
open scoped Classical

variable {K : Set ℂ} {x y t u v : ℝ} {p q : ℂ}

/-- Exactly the heights between the two sections can accommodate
the indicated horizontal segment. -/
theorem seg_iff (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Icc 0 (maximum K)) :
    (∃ p : ℂ, p.im = y ∧ Seg K (t:ℂ) p) ↔ y ∈ Icc (lower K t) (upper K t) := by
  rw [← longer_iff hK hs ht]
  constructor
  · rintro ⟨p,rfl,hp,hq⟩
    refine ⟨⟨_,hp,rfl⟩,?_⟩
    simpa using chord_le hK hp hq rfl (by simp)
  · rintro ⟨hy,hw⟩
    have hm := (fiber_compact hK y).sInf_mem (fiber_nonempty hy)
    refine ⟨_,rfl,mem_fiber.mp hm,?_⟩
    have hn : sInf (fiber K y) + t ∈ fiber K y := by
      apply (fiber_eq hK hy).ge
      exact ⟨le_add_of_nonneg_right ht.1,by unfold length at hw; linarith⟩
    convert mem_fiber.mp hn using 1
    apply Complex.ext <;> simp

/-- The area of the maximal horizontal parallelogram with prescribed
side t is t times the section separation. -/
theorem F_eq (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Icc 0 (maximum K)) :
    F K (t:ℂ) = t * separation K t := by
  have hl := (lower_spec hK hs ht).1.2.trans (upper_spec hK hs ht).1.1
  obtain ⟨p,hp,h₁⟩ := (seg_iff hK hs ht).mpr (right_mem_Icc.mpr hl)
  obtain ⟨q,hq,h₂⟩ := (seg_iff hK hs ht).mpr (left_mem_Icc.mpr hl)
  have he (p q : ℂ) : det (t:ℂ) (p-q) = t*(p.im-q.im) := by simp [det]
  apply le_antisymm
  · obtain ⟨a,b,ha,hb,e⟩ := hK.exists_F_of_seg h₁
    have ha' := (seg_iff hK hs ht (y := a.im)).mp ⟨_,rfl,ha⟩
    have hb' := (seg_iff hK hs ht (y := b.im)).mp ⟨_,rfl,hb⟩
    rw [← e,he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub ha'.2 hb'.1) ht.1
  · rw [separation,← hp,← hq,← he]
    exact hK.det_le_F h₁ h₂

/-- The intermediate section length used in the determinant comparison. -/
theorem unit_separation (hK : Body K) (hs : StrictConvex ℝ K)
    (ht : t ∈ Icc 0 (maximum K)) (hh : 1 < separation K t) :
    ∃! k, k ∈ Ioo t (maximum K) ∧ separation K k = 1 := by
  have hint : Icc t (maximum K) ⊆ Icc 0 (maximum K) := Icc_subset_Icc ht.1 le_rfl
  have hv := intermediate_value_Icc' ht.2 ((separation_continuous hK hs).mono hint)
  obtain ⟨k,hk,he⟩ := hv ⟨by rw [separation_zero hK hs]; exact zero_le_one,hh.le⟩
  have h₁ : t < k := lt_of_le_of_ne hk.1 (by rintro rfl; exact hh.ne he.symm)
  have h₂ : k < maximum K := lt_of_le_of_ne hk.2 (by
    intro eq
    rw [eq,separation_zero hK hs] at he
    exact zero_ne_one he)
  refine ⟨k,⟨⟨h₁,h₂⟩,he⟩,?_⟩
  rintro u ⟨hu,hg⟩
  exact (separation_decreasing hK hs).injOn (hint ⟨hu.1.le,hu.2.le⟩) (hint hk)
    (hg.trans he.symm)

end
end Pessimal.Horizontal


namespace Pessimal
noncomputable section
open Set Filter Topology Horizontal

/-- All horizontal-section conclusions on their closed domains,
including the extreme heights and the top of the length range. -/
theorem Body.section_lengths {K : Set ℂ} (hK : Body K) (hs : StrictConvex ℝ K) :
    heights K = Icc (bottom K) (top K) ∧
    StrictConcaveOn ℝ (heights K) (Horizontal.length K) ∧
    ContinuousOn (Horizontal.length K) (heights K) ∧
    Horizontal.length K (bottom K) = 0 ∧ Horizontal.length K (top K) = 0 ∧
    0 < maximum K ∧ peak K ∈ Ioo (bottom K) (top K) ∧
    (∀ y ∈ heights K, Horizontal.length K y ≤ maximum K) ∧
    {y ∈ heights K | Horizontal.length K y = maximum K} = {peak K} ∧
    (∀ t ∈ Ioo 0 (maximum K), lower K t < peak K ∧ peak K < upper K t ∧
      {y ∈ heights K | Horizontal.length K y = t} = {lower K t,upper K t}) ∧
    ContinuousOn (separation K) (Icc 0 (maximum K)) ∧
    StrictAntiOn (separation K) (Icc 0 (maximum K)) ∧
    separation K (maximum K) = 0 ∧
    Tendsto (separation K) (𝓝[<] (maximum K)) (𝓝 0) := by
  refine ⟨heights_eq hK,strict_concavity hK hs,length_continuous hK hs,length_bottom hK hs,
    length_top hK hs,maximum_pos hK hs,peak_inside hK hs,fun _ => le_maximum hK hs,?_,
    fun _ => two_sections hK hs,separation_continuous hK hs,separation_decreasing hK hs,
    separation_zero hK hs,separation_limit hK hs⟩
  rw [exact_levels hK hs (right_mem_Icc.mpr (maximum_pos hK hs).le),
    (at_maximum hK hs).1,(at_maximum hK hs).2,pair_eq_singleton]

end
end Pessimal
