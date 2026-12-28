module

public import Universal.FanArea
public import Certificate.Geometry

@[expose] public section

/- The cap inequalities for the two marked polygons. -/
namespace Pessimal.Cert
noncomputable section
open Set

variable {K : Set ℂ} {oct : Bool} {v : Params}

namespace Params

/-- The signed double area of the polygonal fan, independently of the
chosen center. -/
theorem fan_area (v : Params) (oct : Bool) (o : ℂ) :
    (∑ i ∈ Finset.range (nverts oct),
      Cap.side (v.point oct i) (v.point oct ((i+1)%nverts oct)) o) =
      v.poly oct := by
  cases oct <;>
    norm_num [nverts, Finset.sum_range_succ, point, point12, poly, Cap.side, det] <;> ring

end Params

/-- The only hypothesis on the vertices needed for the polygon area. -/
structure OrientedPolygon (oct : Bool) (v : Params) : Prop where
  oriented : ∀ i < nverts oct, ∀ j < nverts oct, j ≠ i → j ≠ (i+1) % nverts oct →
    0 < det (v.edge oct i) (v.point oct j - v.point oct i)

theorem Marked.polygon (h : Marked K oct v) : OrientedPolygon oct v := ⟨h.oriented⟩

private theorem nverts_gt_two (oct : Bool) : 2 < nverts oct := by
  cases oct <;> decide

private theorem cyclic_lt (oct : Bool) (i : ℕ) : (i+1)%nverts oct < nverts oct :=
  Nat.mod_lt _ (lt_trans (by decide : 0 < 2) (nverts_gt_two oct))

private theorem distinct_edge {i j : ℕ} (hi : i < nverts oct) (hj : j < nverts oct)
    (hne : i ≠ j) :
    (j ≠ i ∧ j ≠ (i+1)%nverts oct) ∨
      ((j+1)%nverts oct ≠ i ∧ (j+1)%nverts oct ≠ (i+1)%nverts oct) := by
  cases oct <;> norm_num [nverts] at hi hj ⊢ <;> omega

namespace OrientedPolygon

variable (h : OrientedPolygon oct v)
include h

theorem inside_side {i j : ℕ} (hi : i < nverts oct) (hj : j < nverts oct) :
    0 ≤ Cap.side (v.point oct i) (v.point oct ((i+1)%nverts oct)) (v.point oct j) := by
  by_cases h₁ : j = i
  · rw [h₁,Cap.side_start]
  by_cases h₂ : j = (i+1)%nverts oct
  · rw [h₂,Cap.side_end]
  exact (h.oriented i hi j hj h₁ h₂).le

theorem inside_edge {i j : ℕ} (hi : i < nverts oct) (hj : j < nverts oct) (hne : i ≠ j) :
    Cap.Inner (v.point oct i) (v.point oct ((i+1)%nverts oct))
      (v.point oct j) (v.point oct ((j+1)%nverts oct)) := by
  refine ⟨h.inside_side hi hj,h.inside_side hi (cyclic_lt oct j),?_⟩
  rcases distinct_edge hi hj hne with ha | hb
  · exact Or.inl (h.oriented i hi j hj ha.1 ha.2)
  · exact Or.inr (h.oriented i hi _ (cyclic_lt oct j) hb.1 hb.2)

theorem center_in {S : Set ℂ} (hc : Convex ℝ S)
    (hv : ∀ i < nverts oct, v.point oct i ∈ S) :
    ∃ o ∈ S, ∀ i < nverts oct,
      0 < Cap.side (v.point oct i) (v.point oct ((i+1)%nverts oct)) o := by
  have h0 : 0 < nverts oct := lt_trans (by decide : 0 < 2) (nverts_gt_two oct)
  have h2 := nverts_gt_two oct
  have hp := hv 0 h0
  have hq := hv 2 h2
  have hs : 0 < (1/2:ℝ) := by norm_num
  have he : (1/2:ℝ) + 1/2 = 1 := by norm_num
  refine ⟨_,hc hp hq hs.le hs.le he,?_⟩
  intro i hi
  rw [Cap.side_mix _ _ _ _ he]
  have hnc : ((0:ℕ) ≠ i ∧ (0:ℕ) ≠ (i+1)%nverts oct) ∨
      ((2:ℕ) ≠ i ∧ (2:ℕ) ≠ (i+1)%nverts oct) := by
    cases oct <;> norm_num [nverts] at hi ⊢ <;> omega
  rcases hnc with ha | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos hs (h.oriented i hi 0 h0 ha.1 ha.2))
      (mul_nonneg hs.le (h.inside_side hi h2))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le (h.inside_side hi h0))
      (mul_pos hs (h.oriented i hi 2 h2 hb.1 hb.2))

end OrientedPolygon

namespace Marked

variable (h : Marked K oct v)
include h

/-- The open parts of two distinct caps are disjoint. -/
theorem disjoint_caps {i j : ℕ} (hi : i < nverts oct) (hj : j < nverts oct) (hn : i ≠ j) :
    Disjoint {x ∈ K | 0 < det (x - v.point oct i) (v.edge oct i)}
      {x ∈ K | 0 < det (x - v.point oct j) (v.edge oct j)} := by
  apply disjoint_left.mpr
  rintro x ⟨hx,h₁⟩ ⟨_,h₂⟩
  have hh := Cap.separation h.body h.strict (h.vertex i hi)
    (h.vertex _ (cyclic_lt oct i)) (h.body.mem_of_frontier (h.vertex j hj))
    (h.body.mem_of_frontier (h.vertex _ (cyclic_lt oct j))) (h.polygon.inside_edge hi hj hn)
    (h.polygon.inside_edge hj hi hn.symm) hx (by rw [Cap.side_neg]; exact neg_nonpos.mpr h₁.le)
  rw [Cap.side_neg, neg_nonneg] at hh
  exact (not_lt_of_ge hh) h₂

/-- Each cap has a highest point inside the remaining closed inner
half-planes. The doubled areas of the corresponding cap triangles and
the polygonal fan together are bounded by twice the area of the body. -/
theorem caps :
    ∃ d : ℕ → ℝ, (∀ i < nverts oct, 0 ≤ d i) ∧
      (∀ i < nverts oct, ∀ z ∈ K, det (z - v.point oct i) (v.edge oct i) ≤ d i) ∧
      (∀ i < nverts oct, ∃ z ∈ K, det (z-v.point oct i) (v.edge oct i) = d i ∧
        ∀ j < nverts oct, j ≠ i → det (z-v.point oct j) (v.edge oct j) ≤ 0) ∧
      (∑ i ∈ Finset.range (nverts oct), d i) + v.poly oct ≤ 2 * area K := by
  obtain ⟨o,ho,hpos⟩ := h.polygon.center_in h.body.convex
    (fun i hi => h.body.mem_of_frontier (h.vertex i hi))
  have he := Cap.sum_bound (s := Finset.range (nverts oct)) (a := v.point oct)
    (b := fun i => v.point oct ((i+1)%nverts oct)) h.body h.strict
    (fun i hi => h.vertex i (Finset.mem_range.mp hi))
    (fun i _ => h.vertex _ (cyclic_lt oct i))
    (fun _ hi _ hj => h.polygon.inside_edge (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    ho (fun i hi => hpos i (Finset.mem_range.mp hi))
  rw [Params.fan_area] at he
  simpa only [Finset.mem_range,Params.edge] using he

end Marked
end
end Pessimal.Cert
