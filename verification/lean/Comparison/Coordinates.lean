module

public import Comparison.Bound
public import Certificate.Geometry

@[expose] public section

/- Coordinate consequences used after normalizing two rectangles.
Only the definitions of the coordinates and of a marked polygon are
imported from the finite verification. The estimates also hold for
any lower bound d on the half-length area with the given small area. -/
namespace Pessimal
noncomputable section
open Complex

variable {K : Set ℂ} {d : ℝ} {p q r s : ℂ}

namespace Body

theorem four_point_threshold (h : Body K) (hb : ChordBound K d)
    (hs : area K < 44/25 * d) (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) (hs' : s ∈ K) :
    |det (p-q) (r-s)| ≤ 4 * maxDet K ∧ 4 * maxDet K < 4*d / (579/400) := by
  have hu := (lt_div_iff₀ h.maxDet_pos).mp (h.threshold_of_chordBound hb hs)
  exact ⟨(h.four_points hq hp hs' hr).1,
    (lt_div_iff₀ (by norm_num : (0:ℝ) < 579/400)).mpr (by linarith only [hu])⟩

theorem normalized_range (h : Body K) (hb : ChordBound K d)
    (hs : area K < 44/25 * d) (hx : (1:ℂ) ∈ sym K) (hy : I ∈ sym K) :
    1 ≤ maxDet K ∧ 579/400 < d / maxDet K ∧ d / maxDet K ≤ d := by
  have hm : 1 ≤ maxDet K := by simpa [det] using h.det_le_maxDet hx hy
  have hd : 0 < d := by linarith only [h.twice_maxDet_le_area,hm,hs]
  exact ⟨hm,h.threshold_of_chordBound hb hs,div_le_self hd.le hm⟩

end Body

namespace Cert

/-- The four-point identity uses the original twelve labels even if
four of the points have been removed in the eight-point convention. -/
theorem Params.four_point_identity (v : Params) :
    det (v.point12 2-v.point12 7) (v.point12 4-v.point12 11) =
      2*(1+v.s+v.x)*(1+v.s) := by
  simp only [Params.point12,Params.s,det,sub_re,sub_im]
  ring

theorem Marked.four_point_bound {oct : Bool} {v : Params} (h : Marked K oct v)
    (hs : area K < 44/25 * v.d) :
    2*(1+v.s+v.x)*(1+v.s) < 4*v.d/(579/400) := by
  have hm (i : ℕ) (hi : i < nverts oct) := h.body.compact.isClosed.frontier_subset (h.vertex i hi)
  have hu : v.point12 2 ∈ K ∧ v.point12 7 ∈ K ∧ v.point12 4 ∈ K ∧ v.point12 11 ∈ K := by
    cases oct
    · exact ⟨hm 2 (by decide),hm 7 (by decide),hm 4 (by decide),hm 11 (by decide)⟩
    · exact ⟨hm 1 (by decide),hm 4 (by decide),hm 2 (by decide),hm 7 (by decide)⟩
  obtain ⟨h2,h7,h4,h11⟩ := hu
  obtain ⟨he,hf⟩ := h.body.four_point_threshold h.chord hs h2 h7 h4 h11
  rw [v.four_point_identity] at he
  exact ((le_abs_self _).trans he).trans_lt hf

end Cert
end
end Pessimal
