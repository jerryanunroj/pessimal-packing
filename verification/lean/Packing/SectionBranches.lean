module

public import Packing.SectionLengths

@[expose] public section

namespace Pessimal.Horizontal
noncomputable section
open Set Filter Topology Metric
open scoped Classical

variable {K : Set ℂ} {x y t u v : ℝ} {p q : ℂ}

def maximum (K : Set ℂ) := sSup (length K '' heights K)

def peak (K : Set ℂ) := Function.invFunOn (length K) (heights K) (maximum K)

def lower (K : Set ℂ) := Function.invFunOn (length K) (Icc (bottom K) (peak K))
def upper (K : Set ℂ) := Function.invFunOn (length K) (Icc (peak K) (top K))

def separation (K : Set ℂ) (t : ℝ) := upper K t - lower K t

theorem length_pos (hK : Body K) (hs : StrictConvex ℝ K) (hy : y ∈ Ioo (bottom K) (top K)) :
    0 < length K y := by
  have he := hy.1.trans hy.2
  have hm := (strict_concavity hK hs).lt_on_openSegment
    (bottom_mem hK) (top_mem hK) he.ne ((openSegment_eq_Ioo he).symm ▸ hy)
  simpa only [length_top hK hs,length_bottom hK hs,min_self] using hm

theorem peak_spec (hK : Body K) (hs : StrictConvex ℝ K) :
    peak K ∈ heights K ∧ length K (peak K) = maximum K := by
  have hm := ((heights_compact hK).image_of_continuousOn (length_continuous hK hs)).sSup_mem
    ((heights_nonempty hK).image (length K))
  exact Function.invFunOn_pos hm

theorem le_maximum (hK : Body K) (hs : StrictConvex ℝ K) (hy : y ∈ heights K) :
    length K y ≤ maximum K :=
  le_csSup ((heights_compact hK).image_of_continuousOn (length_continuous hK hs)).bddAbove
    (mem_image_of_mem _ hy)

theorem maximum_pos (hK : Body K) (hs : StrictConvex ℝ K) : 0 < maximum K := by
  obtain ⟨p,hp⟩ := hK.interior_nonempty
  exact (length_pos hK hs (interior_bounds hK hp)).trans_le
    (le_maximum hK hs ⟨p,interior_subset hp,rfl⟩)

theorem peak_inside (hK : Body K) (hs : StrictConvex ℝ K) :
    peak K ∈ Ioo (bottom K) (top K) :=
  interior_of_length_pos hK hs (peak_spec hK hs).1
    ((maximum_pos hK hs).trans_eq (peak_spec hK hs).2.symm)

theorem peak_unique (hK : Body K) (hs : StrictConvex ℝ K) (hy : y ∈ heights K)
    (he : length K y = maximum K) : y = peak K := by
  have hm {x} (hx : length K x = maximum K) : IsMaxOn (length K) (heights K) x :=
    fun _ hz => (le_maximum hK hs hz).trans_eq hx.symm
  exact (strict_concavity hK hs).eq_of_isMaxOn (hm he) (hm (peak_spec hK hs).2) hy
    (peak_spec hK hs).1

private theorem below (hK : Body K) (hs : StrictConvex ℝ K) :
    Icc (bottom K) (peak K) ⊆ heights K := by
  rw [heights_eq hK]
  exact Icc_subset_Icc le_rfl (peak_inside hK hs).2.le

private theorem above (hK : Body K) (hs : StrictConvex ℝ K) :
    Icc (peak K) (top K) ⊆ heights K := by
  rw [heights_eq hK]
  exact Icc_subset_Icc (peak_inside hK hs).1.le le_rfl

theorem increasing (hK : Body K) (hs : StrictConvex ℝ K) :
    StrictMonoOn (length K) (Icc (bottom K) (peak K)) := by
  intro x hx y hy hxy
  have hx' := below hK hs hx
  have hm := (le_maximum hK hs hx').trans_eq (peak_spec hK hs).2.symm
  have he := hxy.trans_le hy.2
  rcases hy.2.eq_or_lt with rfl|hy'
  · exact lt_of_le_of_ne hm (fun h => he.ne (peak_unique hK hs hx' (h.trans (peak_spec hK hs).2)))
  · have hz : y ∈ openSegment ℝ x (peak K) := by rw [openSegment_eq_Ioo he]; exact ⟨hxy,hy'⟩
    simpa only [min_eq_left hm] using (strict_concavity hK hs).lt_on_openSegment
      hx' (peak_spec hK hs).1 he.ne hz

theorem decreasing (hK : Body K) (hs : StrictConvex ℝ K) :
    StrictAntiOn (length K) (Icc (peak K) (top K)) := by
  intro x hx y hy hxy
  have hy' := above hK hs hy
  have hm := (le_maximum hK hs hy').trans_eq (peak_spec hK hs).2.symm
  have he := hx.1.trans_lt hxy
  rcases hx.1.eq_or_lt with rfl|hx'
  · exact lt_of_le_of_ne hm (fun h => he.ne' (peak_unique hK hs hy' (h.trans (peak_spec hK hs).2)))
  · have hz : x ∈ openSegment ℝ (peak K) y := by rw [openSegment_eq_Ioo he]; exact ⟨hx',hxy⟩
    simpa only [min_eq_right hm] using (strict_concavity hK hs).lt_on_openSegment
      (peak_spec hK hs).1 hy' he.ne hz

theorem lower_spec (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Icc 0 (maximum K)) :
    lower K t ∈ Icc (bottom K) (peak K) ∧ length K (lower K t) = t := by
  have hi := intermediate_value_Icc (peak_inside hK hs).1.le
    ((length_continuous hK hs).mono (below hK hs))
  rw [length_bottom hK hs,(peak_spec hK hs).2] at hi
  exact Function.invFunOn_pos (hi ht)

theorem upper_spec (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Icc 0 (maximum K)) :
    upper K t ∈ Icc (peak K) (top K) ∧ length K (upper K t) = t := by
  have hi := intermediate_value_Icc' (peak_inside hK hs).2.le
    ((length_continuous hK hs).mono (above hK hs))
  rw [length_top hK hs,(peak_spec hK hs).2] at hi
  exact Function.invFunOn_pos (hi ht)

theorem lower_mono (hK : Body K) (hs : StrictConvex ℝ K) :
    StrictMonoOn (lower K) (Icc 0 (maximum K)) := by
  intro t ht u hu htu
  obtain ⟨hl,he⟩ := lower_spec hK hs ht
  obtain ⟨hl',he'⟩ := lower_spec hK hs hu
  exact ((increasing hK hs).lt_iff_lt hl hl').mp (by rwa [he,he'])

theorem upper_anti (hK : Body K) (hs : StrictConvex ℝ K) :
    StrictAntiOn (upper K) (Icc 0 (maximum K)) := by
  intro t ht u hu htu
  obtain ⟨hl,he⟩ := upper_spec hK hs ht
  obtain ⟨hl',he'⟩ := upper_spec hK hs hu
  exact ((decreasing hK hs).lt_iff_gt hl hl').mp (by rwa [he,he'])

private theorem branch_continuous {f g : ℝ → ℝ} {S U : Set ℝ}
    (hc : IsCompact S) (hf : ContinuousOn f S) (hi : InjOn f S)
    (hg : ∀ {t}, t ∈ U → g t ∈ S ∧ f (g t) = t) : ContinuousOn g U := by
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let V := S \ ball (g t) ε
  have hh : IsCompact (f '' V) :=
    (hc.diff isOpen_ball).image_of_continuousOn (hf.mono sdiff_subset)
  have hn : t ∈ (f '' V)ᶜ := by
    rintro ⟨x,hx,eq⟩
    have heq := hi hx.1 (hg ht).1 (eq.trans (hg ht).2.symm)
    exact hx.2 (heq.symm ▸ mem_ball_self he)
  have ha : ∀ᶠ u in 𝓝[U] t, u ∈ (f '' V)ᶜ :=
    mem_nhdsWithin_of_mem_nhds (hh.isClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [ha,eventually_mem_nhdsWithin] with u hu hu'
  by_contra he'
  exact hu ⟨g u,⟨(hg hu').1,he'⟩,(hg hu').2⟩

theorem lower_continuous (hK : Body K) (hs : StrictConvex ℝ K) :
    ContinuousOn (lower K) (Icc 0 (maximum K)) :=
  branch_continuous isCompact_Icc ((length_continuous hK hs).mono (below hK hs))
    (increasing hK hs).injOn (fun h => lower_spec hK hs h)

theorem upper_continuous (hK : Body K) (hs : StrictConvex ℝ K) :
    ContinuousOn (upper K) (Icc 0 (maximum K)) :=
  branch_continuous isCompact_Icc ((length_continuous hK hs).mono (above hK hs))
    (decreasing hK hs).injOn (fun h => upper_spec hK hs h)

theorem at_maximum (hK : Body K) (hs : StrictConvex ℝ K) :
    lower K (maximum K) = peak K ∧ upper K (maximum K) = peak K := by
  have ht := right_mem_Icc.mpr (maximum_pos hK hs).le
  obtain ⟨hl,he⟩ := lower_spec hK hs ht
  obtain ⟨hu,hf⟩ := upper_spec hK hs ht
  exact ⟨peak_unique hK hs (below hK hs hl) he,peak_unique hK hs (above hK hs hu) hf⟩

theorem at_zero (hK : Body K) (hs : StrictConvex ℝ K) :
    lower K 0 = bottom K ∧ upper K 0 = top K := by
  have ht := left_mem_Icc.mpr (maximum_pos hK hs).le
  obtain ⟨hl,he⟩ := lower_spec hK hs ht
  obtain ⟨hu,hf⟩ := upper_spec hK hs ht
  exact ⟨(increasing hK hs).injOn hl (left_mem_Icc.mpr (peak_inside hK hs).1.le)
      (he.trans (length_bottom hK hs).symm),
    (decreasing hK hs).injOn hu (right_mem_Icc.mpr (peak_inside hK hs).2.le)
      (hf.trans (length_top hK hs).symm)⟩

theorem separation_continuous (hK : Body K) (hs : StrictConvex ℝ K) :
    ContinuousOn (separation K) (Icc 0 (maximum K)) :=
  (upper_continuous hK hs).sub (lower_continuous hK hs)

theorem separation_decreasing (hK : Body K) (hs : StrictConvex ℝ K) :
    StrictAntiOn (separation K) (Icc 0 (maximum K)) :=
  fun _ ht _ hu htu => sub_lt_sub (upper_anti hK hs ht hu htu) (lower_mono hK hs ht hu htu)

theorem separation_zero (hK : Body K) (hs : StrictConvex ℝ K) :
    separation K (maximum K) = 0 := by
  rw [separation,(at_maximum hK hs).1,(at_maximum hK hs).2,sub_self]

theorem separation_limit (hK : Body K) (hs : StrictConvex ℝ K) :
    Tendsto (separation K) (𝓝[<] (maximum K)) (𝓝 0) := by
  have ht := (separation_continuous hK hs _ (right_mem_Icc.mpr (maximum_pos hK hs).le)).tendsto
  rw [separation_zero hK hs,nhdsWithin_Icc_eq_nhdsLE (maximum_pos hK hs)] at ht
  exact ht.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem exact_levels (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Icc 0 (maximum K)) :
    {y ∈ heights K | length K y = t} = {lower K t,upper K t} := by
  obtain ⟨hl,he⟩ := lower_spec hK hs ht
  obtain ⟨hu,hf⟩ := upper_spec hK hs ht
  ext y
  simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hy,hg⟩
    rw [heights_eq hK] at hy
    rcases le_total y (peak K) with h|h
    · exact Or.inl ((increasing hK hs).injOn ⟨hy.1,h⟩ hl (hg.trans he.symm))
    · exact Or.inr ((decreasing hK hs).injOn ⟨h,hy.2⟩ hu (hg.trans hf.symm))
  · rintro (rfl|rfl)
    · exact ⟨below hK hs hl,he⟩
    · exact ⟨above hK hs hu,hf⟩

theorem two_sections (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Ioo 0 (maximum K)) :
    lower K t < peak K ∧ peak K < upper K t ∧
      {y ∈ heights K | length K y = t} = {lower K t,upper K t} := by
  have hm := right_mem_Icc.mpr (maximum_pos hK hs).le
  have hi : t ∈ Icc 0 (maximum K) := ⟨ht.1.le,ht.2.le⟩
  exact ⟨(lower_mono hK hs hi hm ht.2).trans_eq (at_maximum hK hs).1,
    (at_maximum hK hs).2.symm.trans_lt (upper_anti hK hs hi hm ht.2),
    exact_levels hK hs hi⟩

theorem longer_iff (hK : Body K) (hs : StrictConvex ℝ K) (ht : t ∈ Icc 0 (maximum K)) :
    y ∈ heights K ∧ t ≤ length K y ↔ y ∈ Icc (lower K t) (upper K t) := by
  obtain ⟨hl,he⟩ := lower_spec hK hs ht
  obtain ⟨hu,hf⟩ := upper_spec hK hs ht
  constructor
  · rintro ⟨hy,hg⟩
    rw [heights_eq hK] at hy
    constructor
    · by_contra! h
      have hw := increasing hK hs ⟨hy.1,h.le.trans hl.2⟩ hl h
      exact hw.not_ge (he.trans_le hg)
    · by_contra! h
      have hw := decreasing hK hs hu ⟨hu.1.trans h.le,hy.2⟩ h
      exact hw.not_ge (hf.trans_le hg)
  · intro hy
    have hm : y ∈ heights K := by
      rw [heights_eq hK]
      exact ⟨hl.1.trans hy.1,hy.2.trans hu.2⟩
    refine ⟨hm,?_⟩
    rcases le_total y (peak K) with h|h
    · exact he.symm.trans_le ((increasing hK hs).monotoneOn hl ⟨hl.1.trans hy.1,h⟩ hy.1)
    · exact hf.symm.trans_le ((decreasing hK hs).antitoneOn ⟨h,hy.2.trans hu.2⟩ hu hy.2)

/-- Interpolate the unique common section length having any requested
separation between zero and the full vertical span. -/
theorem exists_unique_separation (hK : Body K) (hs : StrictConvex ℝ K)
    (hv : v ∈ Icc 0 (top K - bottom K)) :
    ∃! t, t ∈ Icc 0 (maximum K) ∧ separation K t = v := by
  have hi := intermediate_value_Icc' (maximum_pos hK hs).le (separation_continuous hK hs)
  have hz : separation K 0 = top K - bottom K := by
    rw [separation,(at_zero hK hs).1,(at_zero hK hs).2]
  rw [hz,separation_zero hK hs] at hi
  obtain ⟨t,ht,he⟩ := hi hv
  exact ⟨t,⟨ht,he⟩,fun _ h => (separation_decreasing hK hs).injOn h.1 ht (h.2.trans he.symm)⟩

end
end Pessimal.Horizontal
