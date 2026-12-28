module

public import Universal.Motion
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/- The covariogram derivative at every nonzero interior difference.
The boundary may have corners. -/
namespace Pessimal
noncomputable section
open Set Filter Topology
open scoped Pointwise

variable {K : Set ℂ} {p q z w v : ℂ}

def detCLM (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • Complex.imCLM - z.im • Complex.reCLM

@[simp] theorem detCLM_apply (z w : ℂ) : detCLM z w = det z w := rfl

theorem abs_det_le_norm (z w : ℂ) : |det z w| ≤ ‖z‖ * ‖w‖ := by
  have he : det z w = ((starRingEnd ℂ) z * w).im := by
    simp [det,sub_eq_add_neg]
  rw [he,← Complex.norm_conj z,← Complex.norm_mul]
  exact Complex.abs_im_le_norm _

private theorem det_quad (z w : ℂ) {C : ℝ} (hc : 0 < C) :
    C * (det z w)^2 ≤ C * ‖z‖^2 * ‖w‖ * ‖w‖ := by
  have hg := pow_le_pow_left₀ (abs_nonneg _) (abs_det_le_norm z w) 2
  rw [sq_abs,mul_pow] at hg
  exact (mul_le_mul_of_nonneg_left hg hc.le).trans_eq (by ring)

theorem ChordPair.cov_gradient (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) :
    HasFDerivAt (covArea K) (detCLM (p-q)) z := by
  obtain ⟨C,hc,hb⟩ := h.cov_bounds hK hs
  have hd := h.chordDiff_tendsto hK hs
  have hv : Tendsto (fun u => ‖u-z‖) (𝓝 z) (𝓝 0) := by
    have hu : Tendsto (fun u => u) (𝓝 z) (𝓝 z) := tendsto_id
    simpa using (hu.sub (tendsto_const_nhds (x := z))).norm
  have hp : Tendsto (fun u => ‖p-q-chordDiff K u‖) (𝓝 z) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := p-q)).sub hd).norm
  have h₁ : Tendsto (fun u => ‖p-q-chordDiff K u‖ + C * ‖chordDiff K u‖^2 * ‖u-z‖)
      (𝓝 z) (𝓝 0) := by
    simpa using hp.add (((tendsto_const_nhds (x := C)).mul (hd.norm.pow 2)).mul hv)
  have h₂ : Tendsto (fun u => C * ‖p-q‖^2 * ‖u-z‖) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C * ‖p-q‖^2)).mul hv
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hb,h₁.eventually (eventually_lt_nhds hε),
    h₂.eventually (eventually_lt_nhds hε)] with u hu hl hr
  rw [Real.norm_eq_abs,detCLM_apply]
  apply abs_le.mpr
  constructor
  · have he : det (p-q) (u-z) - det (chordDiff K u) (u-z) ≤
        ‖p-q-chordDiff K u‖ * ‖u-z‖ := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_det_le_norm _ _))
      simp only [det,Complex.sub_re,Complex.sub_im]
      ring
    linarith only [hu.1,he,det_quad (chordDiff K u) (u-z) hc,
      mul_le_mul_of_nonneg_right hl.le (norm_nonneg (u-z))]
  · linarith only [hu.2,det_quad (p-q) (u-z) hc,
      mul_le_mul_of_nonneg_right hr.le (norm_nonneg (u-z))]

theorem ChordPair.cov_deriv (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) (v : ℂ) :
    HasDerivAt (fun t : ℝ => covArea K (z+t • v)) (det (p-q) v) 0 := by
  have ht : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hg : HasFDerivAt (covArea K) (detCLM (p-q)) (z+(0:ℝ) • v) := by
    simpa using h.cov_gradient hK hs
  exact hg.comp_hasDerivAt 0 ht

/-- Formula for the first variation throughout the punctured interior
of the full difference body. -/
theorem Body.cov_gradient (hK : Body K) (hs : StrictConvex ℝ K)
    (hz : z ∈ interior (K-K)) (hz0 : z ≠ 0) :
    ∃ p q, ChordPair K z p q ∧ HasFDerivAt (covArea K) (detCLM (p-q)) z := by
  obtain ⟨p,q,h⟩ := hK.interior_pair hz hz0
  exact ⟨p,q,h,h.cov_gradient hK hs⟩

/-- At unit radial scale the rate of overlap lost is the maximal
parallelogram area with the prescribed chord vector. -/
theorem Body.cov_radial (hK : Body K) (hs : StrictConvex ℝ K)
    (hz : z ∈ interior (K-K)) (hz0 : z ≠ 0) :
    HasDerivAt (fun t : ℝ => covArea K (t • z)) (-F K z) 1 := by
  obtain ⟨p,q,h,hg⟩ := hK.cov_gradient hs hz hz0
  have hf : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const z
  have he : -F K z = detCLM (p-q) z := by
    rw [← h.eq_F hK, detCLM_apply]
    unfold det
    ring
  rw [he]
  have hg' : HasFDerivAt (covArea K) (detCLM (p-q)) ((1:ℝ) • z) := by simpa using hg
  exact hg'.comp_hasDerivAt 1 hf

theorem Body.cov_continuousWithinAt (hK : Body K) (hs : StrictConvex ℝ K)
    (hz : z ∈ sym K) (hz0 : z ≠ 0) :
    ContinuousWithinAt (covArea K) (sym K) z := by
  obtain ⟨p,q,h⟩ := hK.exists_chordPair hz hz0
  exact (h.cov_gradient hK hs).continuousAt.continuousWithinAt

end
end Pessimal
