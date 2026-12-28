module

public import Comparison.Trapezoids
public import Comparison.Vertical

@[expose] public section

/- The determinant comparison for every convex body. Neither strict
convexity nor a packing-density bound is assumed. -/
namespace Pessimal
noncomputable section
open Set Complex

variable {K : Set ℂ} {p q r s : ℂ}

theorem Body.four_points (h : Body K) (hp : p ∈ K) (hq : q ∈ K)
    (hr : r ∈ K) (hs : s ∈ K) :
    |det (q-p) (s-r)| ≤ 4 * maxDet K ∧ 4 * maxDet K ≤ 2 * area K := by
  have h1 : (1/2:ℝ) • (q-p) ∈ sym K := by
    refine ⟨q,hq,p,hp,?_⟩
    simp only [real_smul]
    push_cast
    ring
  have h2 : (1/2:ℝ) • (s-r) ∈ sym K := by
    refine ⟨s,hs,r,hr,?_⟩
    simp only [real_smul]
    push_cast
    ring
  have hd := h.abs_det_le_maxDet h1 h2
  have he : det ((1/2:ℝ) • (q-p)) ((1/2:ℝ) • (s-r)) = (1/4)*det (q-p) (s-r) := by
    simp only [det,smul_re,smul_im,smul_eq_mul]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at hd
  constructor <;> linarith only [hd,h.twice_maxDet_le_area]

namespace Comparison.Square

theorem centered (h : Square K) :
    ∃ t : ℂ, ∀ z ∈ K, |(t+z).re| ≤ 1 ∧ |(t+z).im| ≤ 1 := by
  obtain ⟨x,hx,hx'⟩ := h.wide
  obtain ⟨a,ha,b,hb,he⟩ := h.tall
  refine ⟨⟨-1-x.re,-1-b.im⟩,?_⟩
  intro z hz
  have h1 := (h.span hz hx).1
  have h2 := (h.span hx' hz).1
  have h3 := (h.span hz hb).2
  have h4 := (h.span ha hz).2
  simp only [add_re,add_im,abs_le]
  simp at h2
  constructor <;> constructor <;> linarith

/-- Stronger than the product bound: the middle two rows can be chosen
one unit apart with length at least d, and the two unit rows at distance
at least d, simultaneously. -/
theorem twelve_points (h : Square K) {d : ℝ} (hb : ChordBound K d) (hd : 1 ≤ d) :
    ∃ u v p q k, Units K u v ∧ Pair K p q k ∧ d ≤ v.im-u.im ∧ d ≤ k ∧
      3 + (v.im-u.im)*k ≤ 2 * area K := by
  obtain ⟨u,v,hu,he⟩ := h.units
  have h0 := h.body.chordBound_iff.mp hb
  have hh := h0.trans ((h.body.delta_le_F h.one_frontier).trans_eq he.symm)
  obtain ⟨p,q,k,hk⟩ := h.pair hu (hd.trans hh)
  exact ⟨u,v,p,q,k,hu,hk,hh,h0.trans (hk.delta_le h),hk.area h hu⟩

theorem comparison (h : Square K) {d : ℝ} (hb : ChordBound K d) (hd : 1 ≤ d) :
    3 + d^2 ≤ 2 * area K := by
  obtain ⟨u,v,p,q,k,_,_,h₁,h₂,h₃⟩ := h.twelve_points hb hd
  rw [sq]
  exact (add_le_add_right (mul_le_mul h₁ h₂ (zero_le_one.trans hd)
    (zero_le_one.trans (hd.trans h₁))) _).trans h₃

end Comparison.Square

namespace Body

theorem detRatio_pos (h : Body K) : 0 < detRatio K := div_pos h.delta_pos h.maxDet_pos

theorem detRatio_le_two (h : Body K) : detRatio K ≤ 2 :=
  (div_le_iff₀ h.maxDet_pos).mpr h.delta_le_twice_maxDet

/-- The determinant lemma for arbitrary compact convex bodies with
nonempty interior. For ratios below one the four-point bound suffices. -/
theorem determinant_comparison (h : Body K) :
    3 + detRatio K ^ 2 ≤ 2 * area K / maxDet K := by
  rcases le_total (detRatio K) 1 with hd | hd
  · have hb : 4 ≤ 2*area K / maxDet K :=
      (le_div_iff₀ h.maxDet_pos).mpr (by linarith only [h.twice_maxDet_le_area])
    exact le_trans (by nlinarith only [h.detRatio_pos,hd]) hb
  obtain ⟨z,hz,w,hw,he⟩ := h.exists_maxDet
  have hp : 0 < det z w := he.symm ▸ h.maxDet_pos
  have hs := h.maxDet_coordinates hz hw he hp.ne'
  have hb := h.chordBound.frame_symm_image hp.ne'
  have hD : |det z w| = maxDet K := (abs_of_pos hp).trans he
  rw [hD] at hb
  have hu := hs.comparison hb hd
  rwa [area_frame_symm,hD,← mul_div_assoc] at hu

/-- In a candidate counterexample the determinant ratio satisfies the
strict quadratic test, and in particular exceeds 579/400. -/
theorem threshold_of_chordBound {d : ℝ} (h : Body K) (hb : ChordBound K d)
    (hs : area K < 44/25 * d) : 579/400 < d / maxDet K := by
  have hd : 0 < d := by linarith only [h.twice_maxDet_le_area,h.maxDet_pos,hs]
  have h0 : 0 ≤ d / maxDet K := (div_pos hd h.maxDet_pos).le
  have h1 : d / maxDet K ≤ detRatio K :=
    div_le_div_of_nonneg_right (h.chordBound_iff.mp hb) h.maxDet_pos.le
  have h2 : 3 + (d / maxDet K)^2 ≤ 2 * area K / maxDet K :=
    (add_le_add_right (pow_le_pow_left₀ h0 h1 2) _).trans h.determinant_comparison
  have hu : 2*area K / maxDet K < 88/25 * (d / maxDet K) := by
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right h.maxDet_pos).mpr (by linarith only [hs])
  by_contra! hl
  have hv : 0 ≤ 88/25-579/400-d/maxDet K := by linarith only [hl]
  linarith only [h2,hu,mul_nonneg (sub_nonneg.mpr hl) hv]

theorem detRatio_threshold (h : Body K) (hs : area K < 44/25 * delta K) :
    579/400 < detRatio K :=
  h.threshold_of_chordBound h.chordBound hs

/-- In coordinates with both unit axes in the central symmetral the
same strict lower bound holds for the half-length minimum. -/
theorem delta_threshold (h : Body K) (hs : area K < 44/25 * delta K)
    (hx : (1:ℂ) ∈ sym K) (hy : I ∈ sym K) :
    579/400 < delta K := by
  have hb : 1 ≤ maxDet K := by simpa [det] using h.det_le_maxDet hx hy
  have hu := (lt_div_iff₀ h.maxDet_pos).mp (h.detRatio_threshold hs)
  linarith only [hb,hu]

/-- Scalar consequence of the comparison before accounting for the area
between successive vertices of the twelve-point polygon. -/
theorem sqrt_three_delta_le (h : Body K) : Real.sqrt 3 * delta K ≤ area K := by
  have h1 : 2*Real.sqrt 3*detRatio K ≤ 3 + detRatio K ^ 2 := by
    linarith only [sq_nonneg (Real.sqrt 3-detRatio K),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h2 := h1.trans h.determinant_comparison
  unfold detRatio at h2
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right h.maxDet_pos] at h2
  linarith only [h2]

theorem half_length_ratio (h : Body K) :
    Real.sqrt 3 / 2 ≤ area K / (2 * delta K) := by
  apply (le_div_iff₀ (mul_pos two_pos h.delta_pos)).mpr
  linarith only [h.sqrt_three_delta_le]

end Body
end
end Pessimal
