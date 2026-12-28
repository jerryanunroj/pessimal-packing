module

public import Universal.Cross
public import Packing.Strict

@[expose] public section

/- Normalize the maximal determinant of two vectors in the central
symmetral. Only the elementary four-point area bound, change of basis
and half-chord extrema are needed here. -/
namespace Pessimal
noncomputable section
open Set Complex

variable {K : Set ℂ} {x y z w : ℂ}

/-- The maximum oriented determinant of a pair of half-chord vectors. -/
def maxDet (K : Set ℂ) : ℝ :=
  sSup ((fun a : ℂ × ℂ => det a.1 a.2) '' (sym K ×ˢ sym K))

/-- Ratio of the optimal half-length parallelogram area to the maximal determinant. -/
def detRatio (K : Set ℂ) : ℝ := delta K / maxDet K

namespace Body

private theorem determinants_compact (h : Body K) :
    IsCompact ((fun a : ℂ × ℂ => det a.1 a.2) '' (sym K ×ˢ sym K)) :=
  (h.sym_compact.prod h.sym_compact).image (by unfold det; fun_prop)

theorem exists_maxDet (h : Body K) :
    ∃ z ∈ sym K, ∃ w ∈ sym K, det z w = maxDet K := by
  have h0 : (0:ℂ) ∈ sym K := interior_subset h.zero_mem_interior_sym
  obtain ⟨⟨z,w⟩,⟨hz,hw⟩,he⟩ :=
    h.determinants_compact.sSup_mem ⟨_,(0,0),⟨h0,h0⟩,rfl⟩
  exact ⟨z,hz,w,hw,he⟩

theorem det_le_maxDet (h : Body K) (hz : z ∈ sym K) (hw : w ∈ sym K) :
    det z w ≤ maxDet K :=
  le_csSup h.determinants_compact.bddAbove ⟨(z,w),⟨hz,hw⟩,rfl⟩

theorem abs_det_le_maxDet (h : Body K) (hz : z ∈ sym K) (hw : w ∈ sym K) :
    |det z w| ≤ maxDet K := by
  rw [abs_le]
  exact ⟨by linarith only [h.det_le_maxDet hw hz,show det z w = -det w z by unfold det; ring],
    h.det_le_maxDet hz hw⟩

/-- Coordinate-free four-point inequality, with no condition on which
side of the first chord contains the ends of the second chord. -/
theorem twice_maxDet_le_area (h : Body K) : 2 * maxDet K ≤ area K := by
  obtain ⟨z,hz,w,hw,he⟩ := h.exists_maxDet
  rw [← he]
  exact h.sym_det_le hz hw

theorem delta_le_twice_maxDet (h : Body K) : delta K ≤ 2 * maxDet K := by
  obtain ⟨z,hz,_⟩ := h.exists_delta
  obtain ⟨p,q,hp,hq,hd⟩ := h.chordBound _ hz
  have hw : (p-q)/2 ∈ sym K := ⟨p,hp.1,q,hq.1,by ring⟩
  have hf := h.det_le_maxDet (h.sym_closed.frontier_subset hz) hw
  have he : det z ((p-q)/2) = det z (p-q)/2 := by
    rw [← show ((2:ℝ):ℂ) = 2 by norm_num]
    simp only [det,Complex.div_ofReal_re,Complex.div_ofReal_im]
    ring
  linarith only [hd,hf,he]

theorem maxDet_pos (h : Body K) : 0 < maxDet K := by
  linarith only [h.delta_pos,h.delta_le_twice_maxDet]

theorem maxDet_linear_image (h : Body K) (e : ℂ ≃L[ℝ] ℂ) :
    maxDet (e '' K) = |det (e 1) (e I)| * maxDet K := by
  have he (x y : ℂ) : det (e x) (e y) = det (e 1) (e I) * det x y := by
    have hf (v : ℂ) : e v = v.re • e 1 + v.im • e I := by
      rw [← map_smul,← map_smul,← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [hf x,hf y]
    simp only [det,add_re,add_im,smul_re,smul_im,smul_eq_mul]
    ring
  have hl := h.frame_image e
  apply le_antisymm
  · obtain ⟨p,hp,q,hq,ha⟩ := hl.exists_maxDet
    rw [sym_frame] at hp hq
    obtain ⟨a,ha',rfl⟩ := hp
    obtain ⟨b,hb',rfl⟩ := hq
    rw [← ha,he]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.abs_det_le_maxDet ha' hb') (abs_nonneg _)
  · obtain ⟨a,ha,b,hb,hf⟩ := h.exists_maxDet
    have hm {z : ℂ} (hz : z ∈ sym K) : e z ∈ sym (e '' K) := by
      rw [sym_frame]
      exact mem_image_of_mem _ hz
    have hd := hl.abs_det_le_maxDet (hm ha) (hm hb)
    rwa [he,hf,abs_mul,abs_of_pos h.maxDet_pos] at hd

end Body

theorem maxDet_translate (K : Set ℂ) (t : ℂ) :
    maxDet ((fun p => t+p) '' K) = maxDet K := by rw [maxDet,sym_translate]; rfl

namespace Comparison

/-- A maximizing pair is the ordered pair of coordinate vectors.
Consequently the two coordinate spans are both exactly two. -/
structure Square (K : Set ℂ) : Prop where
  body : Body K
  horiz : (1:ℂ) ∈ sym K
  vert : I ∈ sym K
  best : ∀ z ∈ sym K, ∀ w ∈ sym K, det z w ≤ 1

namespace Square

theorem bounds (h : Square K) (hz : z ∈ sym K) : |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  simp only [abs_le]
  have hx := h.best _ hz _ h.vert
  have hx' := h.best _ h.vert _ hz
  have hy := h.best _ h.horiz _ hz
  have hy' := h.best _ hz _ h.horiz
  simp [det] at hx hx' hy hy'
  exact ⟨⟨by linarith,hx⟩,by linarith,hy⟩

theorem span (h : Square K) (hx : x ∈ K) (hy : y ∈ K) :
    x.re - y.re ≤ 2 ∧ x.im - y.im ≤ 2 := by
  have hz : (1/2:ℝ) • (x-y) ∈ sym K := by
    refine ⟨x,hx,y,hy,?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  obtain ⟨ha,hb⟩ := h.bounds hz
  simp only [abs_le,smul_re,smul_im,smul_eq_mul,sub_re,sub_im] at ha hb
  constructor <;> linarith

theorem wide (h : Square K) : ∃ p, Seg K 2 p := by
  obtain ⟨r,hr,p,hp,he⟩ := h.horiz
  rw [mul_one] at he
  exact ⟨p,hp,by rwa [← he,add_sub_cancel]⟩

theorem tall (h : Square K) :
    ∃ a ∈ K, ∃ b ∈ K, a.im - b.im = 2 := by
  obtain ⟨a,ha,b,hb,he⟩ := h.vert
  exact ⟨a,ha,b,hb,by simpa using congrArg Complex.im he⟩

theorem one_frontier (h : Square K) : (1:ℂ) ∈ frontier (sym K) := by
  refine ⟨subset_closure h.horiz,?_⟩
  intro hi
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hz : (1:ℂ) + ((r/2:ℝ):ℂ) ∈ sym K := by
    apply hr'
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hh := (abs_le.mp (h.bounds hz).1).2
  simp only [add_re,one_re,ofReal_re] at hh
  linarith

end Square
end Comparison

theorem Body.maxDet_coordinates (h : Body K) (hz : z ∈ sym K) (hw : w ∈ sym K)
    (he : det z w = maxDet K) (hn : det z w ≠ 0) :
    Comparison.Square ((frame z w hn).symm '' K) := by
  refine ⟨h.frame_image _,?_,?_,?_⟩
  · rw [sym_frame]
    exact ⟨z,hz,frame_symm_fst hn⟩
  · rw [sym_frame]
    exact ⟨w,hw,frame_symm_snd hn⟩
  · rw [sym_frame]
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [det_frame_symm]
    exact (div_le_one (he.symm ▸ h.maxDet_pos)).mpr (he.symm ▸ h.det_le_maxDet hp hq)

end
end Pessimal
