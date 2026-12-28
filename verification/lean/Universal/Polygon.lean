module

public import Universal.Caps
public import Universal.Marked
public import Universal.FanCover

@[expose] public section

/- The polynomial in the cap budget is exactly twice the Euclidean
area of the convex hull of the marked points. -/
namespace Pessimal.Cert
noncomputable section
open Set Filter MeasureTheory

def Params.hull (v : Params) (oct : Bool) : Set ℂ :=
  convexHull ℝ (v.point oct '' Iio (nverts oct))

namespace Hull

variable {oct : Bool} {v : Params} {o x : ℂ}

def next (oct : Bool) (i : ℕ) := (i+1)%nverts oct

theorem pos (oct : Bool) : 0 < nverts oct := by cases oct <;> decide

theorem lt (oct : Bool) (i : ℕ) : next oct i < nverts oct := Nat.mod_lt _ (pos oct)

theorem neighbors (oct : Bool) {i : ℕ} (hi : i < nverts oct) :
    ∃ j < nverts oct, next oct j = i ∧
      next oct i ≠ j ∧ next oct i ≠ i ∧ i ≠ next oct (next oct i) := by
  refine ⟨(i+(nverts oct-1))%nverts oct,?_⟩
  cases oct <;> norm_num [next,nverts] at hi ⊢ <;> omega

theorem vertex {i : ℕ} (hi : i < nverts oct) : v.point oct i ∈ v.hull oct :=
  subset_convexHull ℝ _ (mem_image_of_mem _ (mem_Iio.mpr hi))

theorem inside (h : OrientedPolygon oct v) {i : ℕ} (hi : i < nverts oct) (hx : x ∈ v.hull oct) :
    0 ≤ Cap.side (v.point oct i) (v.point oct (next oct i)) x := by
  apply convexHull_min _ (Cap.side_convex _ _) hx
  rintro _ ⟨j,hj,rfl⟩
  exact h.inside_side hi hj

theorem fan_cover (h : OrientedPolygon oct v) (ho : o ∈ v.hull oct)
    (hpos : ∀ i < nverts oct, 0 < Cap.side (v.point oct i) (v.point oct (next oct i)) o) :
    (⋃ i ∈ Finset.range (nverts oct), tri o (v.point oct i) (v.point oct (next oct i))) =ᵐ[volume]
      v.hull oct := by
  let p := v.point oct
  let g (i : ℕ) (x : ℂ) := Cap.side (p i) (p (next oct i)) x
  have hgen : ∀ᵐ x : ℂ ∂volume, ∀ (i : ℕ), i < nverts oct →
      g i x ≠ 0 ∧ Cap.side o (p i) x ≠ 0 ∧ Cap.side o (p (next oct i)) x ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro hi
    exact Cap.ordinary (hpos i hi)
  filter_upwards [hgen] with x hx
  constructor
  · intro hx'
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp hx'
    exact tri_subset (convex_convexHull ℝ _) ho (vertex (Finset.mem_range.mp hi))
      (vertex (lt oct i)) hix
  · intro hx'
    have hne : (Finset.range (nverts oct)).Nonempty := ⟨0,Finset.mem_range.mpr (pos oct)⟩
    obtain ⟨i,hif,hmin⟩ := Finset.exists_min_image _ (fun i => g i x / g i o) hne
    have hi := Finset.mem_range.mp hif
    obtain ⟨j,hj,he,h₁,h₂,h₃⟩ := neighbors oct hi
    have hji : 0 < Cap.side (p j) (p i) o := by
      have hh := hpos j hj
      rw [he] at hh
      exact hh
    have hleft : 0 < Cap.side (p j) (p i) (p (next oct i)) := by
      have hh : 0 < Cap.side (p j) (p (next oct j)) (p (next oct i)) :=
        h.oriented j hj (next oct i) (lt oct i) h₁ (by change _ ≠ next oct j; rwa [he])
      rwa [he] at hh
    have hright : 0 < Cap.side (p (next oct i)) (p (next oct (next oct i))) (p i) :=
      h.oriented (next oct i) (lt oct i) i hi h₂.symm h₃
    have hmin' : g i x / g i o ≤ Cap.side (p j) (p i) x / Cap.side (p j) (p i) o := by
      have hh := hmin j (Finset.mem_range.mpr hj)
      unfold g at hh
      rwa [he] at hh
    obtain ⟨hu,hv,hw⟩ := hx i hi
    exact mem_biUnion hif (Cap.triangle_selection (hpos i hi) hji
      (hpos _ (lt oct i)) hleft hright (lt_of_le_of_ne (inside h hi hx') hu.symm)
      hv hw hmin' (hmin _ (Finset.mem_range.mpr (lt oct i))))

end Hull


/-- The convex hull has the area claimed by the polynomial formula,
including when the eight-point convention is used. -/
theorem OrientedPolygon.hull_area {oct : Bool} {v : Params} (h : OrientedPolygon oct v) :
    2 * area (v.hull oct) = v.poly oct := by
  have hconv : Convex ℝ (v.hull oct) := convex_convexHull _ _
  obtain ⟨o,ho,hpos⟩ := h.center_in hconv (fun _ hi => Hull.vertex hi)
  let T (i : ℕ) := tri o (v.point oct i) (v.point oct ((i+1)%nverts oct))
  have hd : (↑(Finset.range (nverts oct)) : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hn
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨s,_,hs,hu⟩ := Cap.triangle_ratio hx
    obtain ⟨t,_,ht,hv⟩ := Cap.triangle_ratio hx'
    have hs' := (mul_lt_mul_iff_left₀ (hpos j hj')).mp
      ((hu _ _ (h.inside_edge hj' hi' hn.symm)).trans_eq ht)
    have ht' := (mul_lt_mul_iff_left₀ (hpos i hi')).mp
      ((hv _ _ (h.inside_edge hi' hj' hn)).trans_eq hs)
    exact (not_lt_of_ge hs'.le) ht'
  have hm : area (v.hull oct) = ∑ i ∈ Finset.range (nverts oct), area (T i) :=
    (measureReal_congr (Hull.fan_cover h ho hpos)).symm.trans
      (measureReal_biUnion_finset hd (fun _ _ => tri_measurable_all _ _ _)
        (fun _ _ => tri_finite _ _ _))
  rw [hm,Finset.mul_sum,← v.fan_area oct o]
  refine Finset.sum_congr rfl ?_
  intro i hi
  unfold T
  rw [tri_area]
  change |Cap.side o (v.point oct i) (v.point oct ((i+1)%nverts oct))| = _
  rw [Cap.side_cycle,abs_of_pos (hpos i (Finset.mem_range.mp hi))]


theorem Marked.hull_area {K : Set ℂ} {oct : Bool} {v : Params} (h : Marked K oct v) :
    2 * area (v.hull oct) = v.poly oct := h.polygon.hull_area

end
end Pessimal.Cert

namespace Pessimal.Layout
noncomputable section
open Set Cert

/-- The hull of the rectangles alone has the same area for every allowed
offset. This holds below D = 2 as well, before adding the four other points. -/
theorem rectangle_hull {R : ℝ} {K : Set ℂ} {v : Params} (h : Layout R K v.d v.x v.y) :
    2 * area (v.hull true) = v.d^2 + 2*v.d - 1 :=
  OrientedPolygon.hull_area ⟨(h.rows8 (v := v)).oriented8⟩

end
end Pessimal.Layout
