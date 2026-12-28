module

public import Universal.Sectors

@[expose] public section

/- A sum of twice-triangle areas controlled by the area of the body. -/
namespace Pessimal.Cap
noncomputable section
open Set MeasureTheory

variable {K : Set ℂ} {o : ℂ} {a b : ℕ → ℂ} {s : Finset ℕ}

theorem sum_bound (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : ∀ i ∈ s, a i ∈ frontier K) (hb : ∀ i ∈ s, b i ∈ frontier K)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Inner (a i) (b i) (a j) (b j))
    (ho : o ∈ K) (hpos : ∀ i ∈ s, 0 < side (a i) (b i) o) :
    ∃ d : ℕ → ℝ, (∀ i ∈ s, 0 ≤ d i) ∧
      (∀ i ∈ s, ∀ z ∈ K, det (z-a i) (b i-a i) ≤ d i) ∧
      (∀ i ∈ s, ∃ z ∈ K, det (z-a i) (b i-a i) = d i ∧
        ∀ j ∈ s, j ≠ i → det (z-a j) (b j-a j) ≤ 0) ∧
      (∑ i ∈ s, d i) + (∑ i ∈ s, side (a i) (b i) o) ≤ 2 * area K := by
  let F (i : ℕ) (x : ℂ) := det (x-a i) (b i-a i)
  have he (i : ℕ) : ∃ z ∈ K, IsMaxOn (F i) K z :=
    hK.compact.exists_isMaxOn ⟨o,ho⟩ (by unfold F det; fun_prop)
  choose z hz hmax using he
  let d (i : ℕ) := F i (z i)
  have hd (i : ℕ) (hi : i ∈ s) : 0 ≤ d i := by
    have hh := hmax i (hK.mem_of_frontier (ha i hi))
    simpa [d,F,det] using hh
  have hout (i : ℕ) (hi : i ∈ s) : side (a i) (b i) (z i) ≤ 0 := by
    rw [side_neg]
    exact neg_nonpos.mpr (hd i hi)
  have hin (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hn : j ≠ i) :
      0 ≤ side (a j) (b j) (z i) :=
    separation hK hs (ha i hi) (hb i hi) (hK.mem_of_frontier (ha j hj))
      (hK.mem_of_frontier (hb j hj)) (hpair i hi j hj hn.symm) (hpair j hj i hi hn)
      (hz i) (hout i hi)
  refine ⟨d,hd,fun i _ _ hx => hmax i hx,?_,?_⟩
  · intro i hi
    refine ⟨z i,hz i,rfl,?_⟩
    intro j hj hn
    have hi' := hin i hi j hj hn
    rwa [side_neg,neg_nonneg] at hi'
  let S (i : ℕ) := sector o (a i) (b i) (z i)
  have hsub (i : ℕ) (hi : i ∈ s) : S i ⊆ K :=
    sector_subset hK.convex ho (hK.mem_of_frontier (ha i hi))
      (hK.mem_of_frontier (hb i hi)) (hz i)
  have hdis : (s : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hn
    exact sector_disjoint (hpair i hi j hj hn) (hpair j hj i hi hn.symm)
      (hpos i hi) (hpos j hj) (hout i hi) (hin i hi j hj hn.symm)
      (hout j hj) (hin j hj i hi hn)
  have hm : area (⋃ i ∈ s, S i) = ∑ i ∈ s, area (S i) :=
    measureReal_biUnion_finset hdis (fun _ _ => sector_measurable _ _ _ _)
      (fun i hi => measure_ne_top_of_subset (hsub i hi) hK.compact.measure_ne_top)
  have hsum : (∑ i ∈ s, area (S i)) ≤ area K := by
    rw [← hm]
    exact measureReal_mono (iUnion_subset fun i => iUnion_subset (hsub i))
      hK.compact.measure_ne_top
  calc
    _ = ∑ i ∈ s, 2 * area (S i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      unfold S
      rw [sector_area (hpos i hi) (hout i hi), side_neg (a i) (b i) (z i), neg_neg]
    _ = 2 * ∑ i ∈ s, area (S i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * area K := mul_le_mul_of_nonneg_left hsum two_pos.le

end
end Pessimal.Cap
