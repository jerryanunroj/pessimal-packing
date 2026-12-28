module

public import Near.Common

@[expose] public section

/- Compactness arguments for bodies approaching the convex hull of seven points. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric

variable {m : Fin 7 → ℂ} {K : ℕ → Set ℂ}

theorem vertex_mem (m : Fin 7 → ℂ) (i : Fin 7) : m i ∈ convexHull ℝ (range m) :=
  subset_convexHull ℝ _ (mem_range_self _)

theorem model_compact (m : Fin 7 → ℂ) : IsCompact (convexHull ℝ (range m)) :=
  (finite_range m).isCompact_convexHull ℝ

/-- One-sided proximity suffices to identify limits, including limits along
subsequences or arbitrary finer filters after affine normalization. -/
theorem limit_mem_of_close
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ K n,
      ∃ y ∈ convexHull ℝ (range m), dist z y < ε)
    {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → ℕ} (hφ : Tendsto φ l atTop)
    {x : ι → ℂ} {p : ℂ} (hx : ∀ᶠ n in l, x n ∈ K (φ n)) (hp : Tendsto x l (𝓝 p)) :
    p ∈ convexHull ℝ (range m) := by
  apply ((model_compact m).isClosed.mem_iff_infDist_zero ⟨_,vertex_mem m 0⟩).mpr
  have ht := (continuous_infDist_pt (convexHull ℝ (range m))).continuousAt.tendsto.comp hp
  apply le_antisymm _ infDist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  apply le_of_tendsto ht
  filter_upwards [hx,hφ.eventually (hclose ε hε)] with n hn hh
  obtain ⟨y,hy,hd⟩ := hh (x n) hn
  exact (infDist_le_dist_of_mem hy).trans hd.le

structure Approx (m : Fin 7 → ℂ) (K : ℕ → Set ℂ) : Prop where
  body : ∀ n, Body (K n)
  tends : Tendsto (fun n => hausdorffDist (K n) (convexHull ℝ (range m))) atTop (𝓝 0)

namespace Approx

variable (h : Approx m K)
include h

theorem finite (n : ℕ) :
    hausdorffEDist (K n) (convexHull ℝ (range m)) ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded
    ((h.body n).interior_nonempty.mono interior_subset) ⟨_,vertex_mem m 0⟩
    (h.body n).compact.isBounded (model_compact m).isBounded

theorem limit_mem {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {x : ℕ → ℂ} {p : ℂ} (hx : ∀ᶠ n in l, x n ∈ K n) (hp : Tendsto x l (𝓝 p)) :
    p ∈ convexHull ℝ (range m) := by
  apply ((model_compact m).isClosed.mem_iff_infDist_zero ⟨_,vertex_mem m 0⟩).mpr
  have ht := (continuous_infDist_pt (convexHull ℝ (range m))).continuousAt.tendsto.comp hp
  apply le_antisymm _ infDist_nonneg
  exact le_of_tendsto_of_tendsto ht (h.tends.mono_left hl)
    (hx.mono fun n hn => infDist_le_hausdorffDist_of_mem hn (h.finite n))

theorem vertices :
    ∃ A : ℕ → Fin 7 → ℂ, (∀ n i, A n i ∈ K n) ∧ Tendsto A atTop (𝓝 m) := by
  let r (n : ℕ) := hausdorffDist (K n) (convexHull ℝ (range m)) + 1/((n:ℝ)+1)
  have he (n : ℕ) (i : Fin 7) : ∃ a ∈ K n, dist a (m i) < r n :=
    exists_dist_lt_of_hausdorffDist_lt' (vertex_mem m i) (lt_add_of_pos_right _ (by positivity))
      (h.finite n)
  choose A hA hd using he
  refine ⟨A,hA,tendsto_pi_nhds.mpr ?_⟩
  intro i
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,zero_add] using h.tends.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => dist_nonneg) (fun n => (hd n i).le))

/-- Pointwise convergence along convergent sequences implies uniform
one-sided proximity after changing coordinates. -/
theorem image_close {f : ℕ → ℂ → ℂ}
    (hf : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → ℂ) (p : ℂ),
      Tendsto x atTop (𝓝 p) → Tendsto (fun n => f (φ n) (x n)) atTop (𝓝 p))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ f n '' K n,
      ∃ y ∈ convexHull ℝ (range m), dist z y < ε := by
  by_contra hn
  have hbad : ∃ᶠ n in atTop, ∃ z ∈ f n '' K n,
      ∀ y ∈ convexHull ℝ (range m), ε ≤ dist z y := by
    rw [not_eventually] at hn
    push Not at hn
    exact hn
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop hbad
  have he (n : ℕ) : ∃ x ∈ K (φ n), ∀ y ∈ convexHull ℝ (range m),
      ε ≤ dist (f (φ n) x) y := by
    obtain ⟨_,⟨x,hx,rfl⟩,hh⟩ := hb n
    exact ⟨x,hx,hh⟩
  choose x hx hfar using he
  let r (n : ℕ) := hausdorffDist (K (φ n)) (convexHull ℝ (range m)) + 1/((n:ℝ)+1)
  have hnear (n : ℕ) : ∃ y ∈ convexHull ℝ (range m), dist (x n) y < r n :=
    exists_dist_lt_of_hausdorffDist_lt (hx n) (lt_add_of_pos_right _ (by positivity))
      (h.finite (φ n))
  choose y hy hdist using hnear
  obtain ⟨p,hp,ψ,hψ,hyp⟩ := (model_compact m).tendsto_subseq hy
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_apply,zero_add] using
      (h.tends.comp hφ.tendsto_atTop).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hxp : Tendsto (x ∘ ψ) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := (hr.comp hψ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hyp)
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun n => (dist_triangle _ (y (ψ n)) _).trans
        (add_le_add_left (hdist (ψ n)).le _))
  have hlim := hf (φ ∘ ψ) (hφ.comp hψ) (x ∘ ψ) p hxp
  exact (not_lt_of_ge (ge_of_tendsto (tendsto_iff_dist_tendsto_zero.mp hlim)
    (.of_forall fun n => hfar (ψ n) p hp))) hε

end Approx
end
end Pessimal.Near
