module

public import Universal.Polygon
public import Packing.Strict
public import Packing.Optimal

@[expose] public section

/- Both the classical comparison with √3/2 and the bounds for the
subdivision follow directly from the area of this polygon. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory Cert

/-- The extra triangle with apex Pᵢ, used for i = 0, 3, 6, 9. -/
def Cert.Params.added (v : Params) (i : ℕ) : Set ℂ :=
  tri (v.point12 ((i+11)%12)) (v.point12 i) (v.point12 ((i+1)%12))

/-- The horizontal and vertical pairs of triangles have the same total
area. The individual heights depend on the offsets b and h. -/
theorem Cert.Params.added_areas {v : Params} (hb : |v.b| ≤ v.r) (hh : |v.h| ≤ v.r) :
    2*area (v.added 0) = v.r + v.b ∧ 2*area (v.added 6) = v.r - v.b ∧
    2*area (v.added 3) = v.r + v.h ∧ 2*area (v.added 9) = v.r - v.h := by
  have b := abs_le.mp hb
  have g := abs_le.mp hh
  simp only [Params.added,tri_area]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [Params.point12,det] <;>
    rw [show Params.r v = 1-v.d/2 from rfl] <;>
    unfold Params.r at b g <;>
    first | (rw [abs_of_nonneg (by linarith)]; ring)
          | (rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; ring)

theorem Layout.added_area {K : Set ℂ} {v : Params} {R : ℝ}
    (h : Layout R K v.d v.x v.y) (m : Marked K false v) :
    area (v.hull false) = area (v.hull true) +
      (area (v.added 0) + area (v.added 6) + area (v.added 3) + area (v.added 9)) ∧
    area (v.hull false) - area (v.hull true) = 2 - v.d := by
  obtain ⟨_,_,hb,_,hh⟩ := m.twelve rfl
  have ht := Params.added_areas hb hh
  have hs := h.rectangle_hull (v := v)
  have hp : 2*area (v.hull false) = 3 + v.d^2 := m.hull_area
  unfold Params.r at ht
  constructor <;> linarith only [ht,hs,hp]

namespace Cert.Marked

variable {K : Set ℂ} {v : Params} {oct : Bool}

theorem hull_subset (h : Marked K oct v) : v.hull oct ⊆ K := by
  apply convexHull_min _ h.body.convex
  rintro _ ⟨i,hi,rfl⟩
  exact h.body.mem_of_frontier (h.vertex i hi)

theorem polygon_bound (h : Marked K oct v) :
    3 + v.d^2 ≤ 2 * area (v.hull oct) ∧ 2 * area (v.hull oct) ≤ 2 * area K := by
  refine ⟨?_,mul_le_mul_of_nonneg_left
    (measureReal_mono h.hull_subset h.body.compact.measure_ne_top) (by norm_num)⟩
  rw [h.hull_area]
  cases oct
  · exact le_rfl
  · have hd := (h.eight rfl).1
    change _ ≤ v.d^2 + 2*v.d - 1
    linarith

theorem area_ratio (h : Marked K oct v) :
    Real.sqrt 3 / 2 ≤ (3 + v.d^2) / (4*v.d) ∧
      (3 + v.d^2) / (4*v.d) ≤ area K / (2*v.d) := by
  have hp := zero_lt_one.trans h.one_lt
  rw [le_div_iff₀ (by positivity : 0 < 4*v.d),
      div_le_div_iff₀ (by positivity : 0 < 4*v.d) (by positivity : 0 < 2*v.d)]
  constructor
  · linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sq_nonneg (v.d-Real.sqrt 3)]
  · linarith only [mul_le_mul_of_nonneg_right
      (h.polygon_bound.1.trans h.polygon_bound.2) hp.le]

theorem strict_range (h : Marked K oct v) (small : area K < 2*(22/25)*v.d) :
    579/400 < v.d ∧ v.d < 9/4 ∧ 0 < v.spare oct := by
  have hi := h.polygon_bound.2
  have low := h.polygon_bound.1.trans hi
  rw [h.hull_area] at hi
  refine ⟨?_,?_,by unfold Params.spare; linarith only [hi,small]⟩
  · by_contra! ht
    have hf : 0 ≤ (579/400-v.d)*(88/25-579/400-v.d) :=
      mul_nonneg (by linarith only [ht]) (by linarith only [ht])
    linarith only [low,small,hf]
  · cases oct
    · linarith only [(h.twelve rfl).1]
    · change v.d^2 + 2*v.d - 1 ≤ _ at hi
      by_contra! ht
      have hf : 0 ≤ (v.d-9/4)*(v.d+9/4-38/25) :=
        mul_nonneg (by linarith only [ht]) (by linarith only [ht])
      linarith only [hi,small,hf]

end Cert.Marked

/-- The inscribed polygon alone recovers the classical estimate, before
testing a single additional chord direction. -/
theorem Body.polygon_comparison {K : Set ℂ} (hK : Body K) :
    Real.sqrt 3 * delta K ≤ area K := by
  have hp := Real.sqrt_nonneg (3:ℝ)
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine bound_from_strict hp ?_ K hK
  intro L hL hs
  by_contra! small
  have ht : Real.sqrt 3 ≤ 2 := by nlinarith
  obtain ⟨M,oct,v,h,sm⟩ := hL.exists_marked hs ht small
  have h₁ := h.area_ratio.1.trans h.area_ratio.2
  have hv := zero_lt_one.trans h.one_lt
  rw [le_div_iff₀ (by positivity : 0 < 2*v.d)] at h₁
  linarith only [h₁,sm]

theorem Body.baseline {K : Set ℂ} (hK : Body K) : Real.sqrt 3 / 2 ≤ dlDensity K := by
  rw [hK.dlDensity_eq,le_div_iff₀ (mul_pos two_pos hK.delta_pos)]
  linarith only [hK.polygon_comparison]

end
end Pessimal
