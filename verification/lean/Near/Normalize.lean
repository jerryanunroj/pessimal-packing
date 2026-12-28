module

public import Near.Transport

@[expose] public section

/- Normalize counterexamples by a convergent choice of the seven support
points. The affine adjustment fixes the three prescribed vertices and
retains one-sided Hausdorff proximity to the limiting hull. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric

variable {m u : Fin 7 → ℂ} {K : Set ℂ} {ρ : ℝ}

private theorem radius (h : ∀ z ∈ K, ∃ y ∈ convexHull ℝ (range m), dist z y < 1) :
    ∀ R : ℝ, (∀ i, ‖m i‖ ≤ R) → ∀ z ∈ K, ‖z‖ ≤ R+1 := by
  intro R hR z hz
  obtain ⟨y,hy,hd⟩ := h z hz
  have hh : range m ⊆ closedBall 0 R := by
    rintro _ ⟨i,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact hR i
  have hm := convexHull_min hh (convex_closedBall _ _) hy
  rw [mem_closedBall,dist_zero_right] at hm
  have hc := dist_triangle z y 0
  rw [dist_zero_right,dist_zero_right] at hc
  linarith

private theorem adjust_bad
    (hp : 0 < Base.orient m) (hu : 0 < Base.orient u)
    (hK : Body K) (ha : area K ≤ 2*ρ*delta K)
    (hn : ¬ AffineCopy (convexHull ℝ (range m)) K)
    (hs : Supports K u)
    (hb : ∀ z ∈ Base.adjust m u '' K, ∃ y ∈ convexHull ℝ (range m), dist z y < 1) :
    Bad ρ m (Base.adjust m u '' K) (fun i => Base.adjust m u (u i)) := by
  obtain ⟨e,t,he,hf⟩ := Base.adjust_affine hp hu
  have hf' : Base.adjust m u '' K = (fun x => t+x) '' (e '' K) := by rw [hf,image_image]
  have hs' : Supports (Base.adjust m u '' K) (fun i => Base.adjust m u (u i)) := by
    rw [hf]
    exact Base.shift_supports hs he t
  refine ⟨?_,?_,?_,Base.adjust_zero m u,Base.adjust_two hu.ne' m,Base.adjust_five hu.ne' m,
    hs'.point,hs'.support,radius hb⟩
  · rw [hf']
    exact (hK.frame_image e).shift_image t
  · rw [hf]
    exact Base.shift_small hK ha e t
  · rw [hf]
    exact Base.shift_nonaffine hn e t

/-- If the local strict inequality fails at every scale, the failures
may be put into a common affine normalization. -/
theorem normalize {m : Fin 7 → ℂ}
    (hp : 0 < det (m 2 - m 0) (m 5 - m 0))
    (hv : ∀ i j : Fin 7, j ≠ i →
      det (m j) (m (i+3)-m (i+4)) < det (m i) (m (i+3)-m (i+4)))
    (ρ : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K, Body K ∧
      Metric.hausdorffDist K (convexHull ℝ (Set.range m)) < ε ∧
      area K ≤ 2*ρ*delta K ∧ ¬ AffineCopy (convexHull ℝ (Set.range m)) K) :
    ∃ (M : ℕ → Fin 7 → ℂ) (K : ℕ → Set ℂ),
      Tendsto M atTop (𝓝 m) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ K n,
        ∃ y ∈ convexHull ℝ (Set.range m), dist z y < ε) ∧
      (∀ᶠ n in atTop, Bad ρ m (K n) (M n)) := by
  choose L hL hd ha hn using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hh : Approx m L := by
    refine ⟨hL,?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => hausdorffDist_nonneg)
      (fun n => (hd n).le)
  obtain ⟨U,hU,hs⟩ := hh.select hv
  have hm : 0 < Base.orient m := hp
  let f (n : ℕ) := Base.adjust m (U n)
  let M (n : ℕ) (i : Fin 7) := f n (U n i)
  let K (n : ℕ) := f n '' L n
  have hM : Tendsto M atTop (𝓝 m) := tendsto_pi_nhds.mpr
    (fun i => Base.adjust_tendsto hm.ne' hU (hU.apply_nhds i))
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ K n,
      ∃ y ∈ convexHull ℝ (Set.range m), dist z y < ε := by
    apply hh.image_close (f := f)
    intro φ hφ x p hx
    exact Base.adjust_tendsto hm.ne' (hU.comp hφ.tendsto_atTop) hx
  refine ⟨M,K,hM,hclose,?_⟩
  filter_upwards [hs,(Base.orient_tendsto hU).eventually (eventually_gt_nhds hm),
    hclose 1 zero_lt_one] with n hs' hu hb
  exact adjust_bad hm hu (hL n) (ha n) (hn n) hs' hb

end
end Pessimal.Near
