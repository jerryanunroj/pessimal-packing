module
public import Certificate.Finitary
public import Certificate.Reserve
public import Packing.Construction

@[expose] public section

namespace Pessimal
noncomputable section
open Set Filter Topology

namespace Cert

/-- Smallest unit of the quadratic budget numerator, divided by six.
If D < 3, increasing the target area ratio by this amount can change
the cap budget by at most one such unit. -/
def step : ℝ := 1 / (6*625*(Q:ℝ)*Q)

theorem step_pos : 0 < step := by norm_num [step,Q]

theorem step_le {ε : ℝ} (he : ε ≤ step) : 44/25 + ε ≤ 2 := by
  norm_num [step,Q] at he
  linarith

/-- The cap triangles give precisely the nonnegative heights appearing
in the row bounds. A uniform reserve covers a uniform change of target. -/
theorem Marked.area {K : Set ℂ} {oct : Bool} {v : Params} (h : Marked K oct v)
    {ε r : ℝ} (he : 0 ≤ ε) (hs : ε ≤ step) (hr : 6*ε ≤ r) (cert : Reserve r oct) :
    (44/25+ε)*v.d ≤ Pessimal.area K := by
  by_contra! small
  obtain ⟨d,hd,legal,bound⟩ := h.cap_vector
  have sum0 : 0 ≤ ∑ i ∈ Finset.range (nverts oct), d i :=
    Finset.sum_nonneg fun i hi => hd i (Finset.mem_range.mp hi)
  have hd3 : v.d < 3 := by
    cases oct
    · exact (h.twelve rfl).1.trans (by norm_num)
    · have hu := small.trans_le (mul_le_mul_of_nonneg_right (step_le hs)
        (zero_le_one.trans h.one_lt.le))
      simp only [Params.poly,Bool.cond_true] at bound
      by_contra! hg
      have ht := mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ v.d+1 by linarith)
      linarith only [sum0,bound,hu,hg,ht]
  have sm : ∑ i ∈ Finset.range (nverts oct), d i < v.spare oct + 6*ε := by
    unfold Params.spare
    linarith only [small,bound,mul_le_mul_of_nonneg_left hd3.le he]
  have hf : Feasible oct v := by
    apply h.feasible
    norm_num [step,Q] at hs ⊢
    linarith only [sum0,sm,hs]
  exact (cert hf legal).not_ge (sm.le.trans (add_le_add_right hr _))

theorem bound_of_reserve {ε : ℝ} (he : 0 ≤ ε) (hs : ε ≤ step)
    (cert : ∀ oct, ∃ r, 6*ε ≤ r ∧ Reserve r oct) (K : Set ℂ) (hK : Body K) :
    (44/25+ε) * delta K ≤ area K := by
  refine bound_from_strict (by positivity : (0:ℝ) ≤ 44/25+ε) ?_ K hK
  intro L hL hstrict
  by_contra! h
  obtain ⟨M,oct,v,hm,small⟩ := hL.exists_marked hstrict (step_le hs) h
  obtain ⟨r,hr,hc⟩ := cert oct
  exact small.not_ge (hm.area he hs hr hc)

/-- Closed subdivisions and the exact leaf inequalities suffice for
the area bound, including bodies with boundary segments. -/
theorem area_bound (checked : Verified) (K : Set ℂ) (hK : Body K) :
    44/25 * delta K ≤ area K := by
  exact checked.coverage.area_bound K hK

/-- Strictness in finitely many comparisons gives a uniform improvement.
The statement makes no claim about the size of the improvement. -/
theorem area_margin (checked : Verified) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → (44/25+ε)*delta K ≤ area K := by
  obtain ⟨a,ha,ca⟩ := checked.reserve false
  obtain ⟨b,hb,cb⟩ := checked.reserve true
  let ε := min step (min a b / 6)
  have he : 0 < ε := lt_min step_pos (div_pos (lt_min ha hb) (by norm_num))
  refine ⟨ε,he,bound_of_reserve he.le (min_le_left _ _) ?_⟩
  have h : 6*ε ≤ min a b := by
    have hu : ε ≤ min a b / 6 := min_le_right _ _
    linarith only [hu]
  intro o
  cases o
  · exact ⟨a,h.trans (min_le_left _ _),ca⟩
  · exact ⟨b,h.trans (min_le_right _ _),cb⟩

theorem density_bound (checked : Verified) (K : Set ℂ) (hK : Body K) :
    22/25 ≤ dlDensity K ∧ dlDensity K ≤ packingDensity K :=
  ⟨hK.universal_lower_bound (area_bound checked K hK), hK.dlDensity_le⟩

theorem packing_limit (checked : Verified) (K : Set ℂ) (hK : Body K) :
    ∃ S, DoubleLattice K S ∧ 22/25 ≤ area K / (2 * delta K) ∧ ∀ c : ℝ → ℂ,
      Tendsto (fun R => fraction (⋃₀ S) (c R) R) atTop (𝓝 (area K / (2 * delta K))) := by
  obtain ⟨z,hz,he⟩ := hK.exists_delta
  obtain ⟨S,hs,ht⟩ := hK.doubleLattice_limit hz
  rw [he] at ht
  refine ⟨S,hs,?_,ht⟩
  rw [le_div_iff₀ (mul_pos (by norm_num) hK.delta_pos)]
  linarith only [area_bound checked K hK]

end Cert
end
end Pessimal
