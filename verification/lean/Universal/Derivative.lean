module

public import Universal.Gradient
import Mathlib.Tactic.Module

@[expose] public section

/- From the covariogram gradient to the one-sided optimality condition. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {p q z w v : ℂ} {d : ℝ}

theorem Body.sym_ray (hK : Body K) (hz : z ∈ sym K) (hv : v ∈ sym K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, z+t • (v-z) ∈ sym K := by
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht hl
  convert hK.sym_convex hz hv (sub_nonneg.mpr hl.le)
    (show (0:ℝ) < t from ht).le (sub_add_cancel _ _) using 1
  module

theorem ChordPair.exp_deriv_nonpos (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) (hz : z ∈ sym K) (hd : 0 < d)
    (hm : ∀ u ∈ sym K, det u w * Real.exp (covArea K u / d) ≤
      det z w * Real.exp (covArea K z / d))
    (hv : v ∈ sym K) :
    d * det (v-z) w + det z w * det (p-q) (v-z) ≤ 0 := by
  have hr := hK.sym_ray hz hv
  have h1 : HasDerivWithinAt (fun t : ℝ => det z w + t*det (v-z) w)
      (det (v-z) w) (Ioi 0) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (det (v-z) w)).const_add
      (det z w)).hasDerivWithinAt (s := Ioi 0))
  have h2 := (((h.cov_deriv hK hs (v-z)).hasDerivWithinAt (s := Ioi 0)).div_const d).exp
  have h3 := h1.mul h2
  have h4 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp h3
  have he (t : ℝ) : det z w + t*det (v-z) w = det (z+t • (v-z)) w := by
    simp only [det, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have h5 := le_of_tendsto h4 (b := 0) (by
    filter_upwards [hr, eventually_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field]
    simp only [Pi.mul_apply, zero_smul, add_zero, zero_mul, sub_zero, he t]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _ ht)) (show 0 < t from ht').le)
  simp only [zero_mul, zero_smul, add_zero] at h5
  have h6 := mul_nonpos_of_nonneg_of_nonpos hd.le h5
  apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (covArea K z/d))
  convert h6 using 1
  field_simp

end
end Pessimal
