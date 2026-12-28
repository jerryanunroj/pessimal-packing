module

public import Near.Exposed
public import Near.Stability

@[expose] public section

/- Simultaneous supports for seven nearby points. The product constraint
is first clipped to a small ball. Every subsequential limit is the
distinguished tuple, so eventually no clipping constraint is active. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric

variable {m u : Fin 7 → ℂ} {r : ℝ} {K : Set ℂ} {x : ℂ}

def clipped (m : Fin 7 → ℂ) (r : ℝ) (K : Set ℂ) : Set (Fin 7 → ℂ) :=
  closedBall m r ∩ {u | ∀ i, u i ∈ K}

theorem clipped_compact (hK : Body K) (m : Fin 7 → ℂ) (r : ℝ) :
    IsCompact (clipped m r K) := by
  apply (isCompact_closedBall m r).inter_right
  rw [ofPred_forall]
  exact isClosed_iInter fun i => hK.compact.isClosed.preimage (continuous_apply i)

structure Maximizes (m : Fin 7 → ℂ) (r : ℝ) (K : Set ℂ) (u : Fin 7 → ℂ) : Prop where
  mem : u ∈ clipped m r K
  best : IsMaxOn supportScore (clipped m r K) u

structure Supports (K : Set ℂ) (u : Fin 7 → ℂ) : Prop where
  point : ∀ i, u i ∈ K
  support : ∀ i, ∀ x ∈ K, det x (oppositeChord u i) ≤ det (u i) (oppositeChord u i)

theorem Maximizes.local_support (h : Maximizes m r K u) (hr : 0 < r) (i : Fin 7)
    (hx : x ∈ K) (hc : dist x (m i) ≤ r) : det x (oppositeChord u i) ≤ det (u i) (oppositeChord u i) := by
  have hd := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp h.mem.1)
  have hv : Function.update u i x ∈ clipped m r K := by
    constructor
    · apply mem_closedBall.mpr
      apply (dist_pi_le_iff hr.le).mpr
      intro j
      by_cases e : j = i
      · rwa [e,Function.update_self]
      · rw [Function.update_of_ne e]
        exact hd j
    · intro j
      by_cases e : j = i
      · rwa [e,Function.update_self]
      · rw [Function.update_of_ne e]
        exact h.mem.2 j
  have he := sub_nonpos.mpr (h.best hv)
  rwa [supportScore_update,sub_nonpos] at he

theorem Maximizes.supports (h : Maximizes m r K u) (hK : Body K) (hr : 0 < r)
    (hu : u ∈ ball m r) : Supports K u := by
  refine ⟨h.mem.2,?_⟩
  intro i z hz
  have hd := (dist_pi_lt_iff hr).mp (mem_ball.mp hu) i
  let g (t : ℝ) := u i + t • (z-u i)
  have he : g 0 ∈ ball (m i) r := by simpa [g,mem_ball] using hd
  have hf : Continuous g := by unfold g; fun_prop
  have hb : ∀ᶠ t in 𝓝[>] 0, g t ∈ ball (m i) r :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds he))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht1,ht2,ht0⟩ := (hb.and (ht.and eventually_mem_nhdsWithin)).exists
  have ht' : 0 < t := ht0
  have hc : g t ∈ K :=
    hK.convex.add_smul_sub_mem (h.mem.2 i) hz ⟨ht'.le,ht2.le⟩
  have hh := h.local_support hr i hc (mem_ball.mp ht1).le
  have hg : det (g t) (oppositeChord u i) = det (u i) (oppositeChord u i) +
      t*(det z (oppositeChord u i) - det (u i) (oppositeChord u i)) := by
    simp only [g,det,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,Complex.sub_re,Complex.sub_im]
    ring
  rw [hg,add_le_iff_nonpos_right] at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh ht')

private theorem partial_choice {α : Type*} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ a, P n a) : ∃ f : ℕ → α, ∀ᶠ n in atTop, P n (f n) := by
  classical
  let f (n : ℕ) := if he : ∃ a, P n a then he.choose else Classical.arbitrary α
  refine ⟨f,h.mono ?_⟩
  intro n hn
  rw [show f n = hn.choose by unfold f; rw [dite_eq_left hn]]
  exact hn.choose_spec


theorem Approx.select {K : ℕ → Set ℂ} (h : Approx m K) (hv : Exposes m m) :
    ∃ M : ℕ → Fin 7 → ℂ, Tendsto M atTop (𝓝 m) ∧ ∀ᶠ n in atTop, Supports (K n) (M n) := by
  obtain ⟨r,hr,hstable⟩ := hv.stable
  obtain ⟨A,hA,hAt⟩ := h.vertices
  have hap : ∀ᶠ n in atTop, A n ∈ closedBall m r :=
    hAt.eventually (eventually_mem_set.mpr (closedBall_mem_nhds m hr))
  have hm : ∀ᶠ n in atTop, ∃ u, Maximizes m r (K n) u := by
    filter_upwards [hap] with n hn
    have hne : (clipped m r (K n)).Nonempty := ⟨A n,hn,hA n⟩
    obtain ⟨u,hu,hh⟩ := (clipped_compact (h.body n) m r).exists_isMaxOn hne
      supportScore_continuous.continuousOn
    exact ⟨u,hu,hh⟩
  obtain ⟨M,hbest⟩ := partial_choice hm
  have hlim : Tendsto M atTop (𝓝 m) := by
    apply (isCompact_closedBall m r).tendsto_nhds_of_unique_mapClusterPt
      (hbest.mono fun _ h => h.mem.1)
    intro u hu hc
    let l := comap M (𝓝 u) ⊓ atTop
    have : NeBot l := neBot_inf_comap_iff_map'.mpr hc
    have hl : l ≤ atTop := inf_le_right
    have ht : Tendsto M l (𝓝 u) := tendsto_comap.mono_left inf_le_left
    have hb := hbest.filter_mono hl
    funext i
    have hxi := h.limit_mem hl (hb.mono fun _ hg => hg.mem.2 i) (ht.apply_nhds i)
    apply (hstable u hu).unique hxi
    have hg : Tendsto (fun n => oppositeChord (M n) i) l (𝓝 (oppositeChord u i)) :=
      (ht.apply_nhds _).sub (ht.apply_nhds _)
    apply le_of_tendsto_of_tendsto
      (tendsto_det ((hAt.apply_nhds i).mono_left hl) hg) (tendsto_det (ht.apply_nhds i) hg)
    filter_upwards [hb,hap.filter_mono hl] with n he ha
    exact he.local_support hr i (hA n i) ((dist_pi_le_iff hr.le).mp (mem_closedBall.mp ha) i)
  refine ⟨M,hlim,?_⟩
  filter_upwards [hbest,hlim.eventually (eventually_mem_set.mpr (ball_mem_nhds m hr))] with n hn hu
  exact hn.supports (h.body n) hr hu

/-- A converging choice of points simultaneously realizing all seven supports. -/
theorem selection {K : ℕ → Set ℂ}
    (hv : ∀ i j : Fin 7, j ≠ i →
      det (m j) (m (i+3)-m (i+4)) < det (m i) (m (i+3)-m (i+4)))
    (hK : ∀ n, Body (K n))
    (hd : Tendsto (fun n => hausdorffDist (K n) (convexHull ℝ (range m))) atTop (𝓝 0)) :
    ∃ M : ℕ → Fin 7 → ℂ, Tendsto M atTop (𝓝 m) ∧
      ∀ᶠ n in atTop, (∀ i, M n i ∈ K n) ∧
        ∀ i, ∀ z ∈ K n, det z (M n (i+3)-M n (i+4)) ≤
          det (M n i) (M n (i+3)-M n (i+4)) := by
  obtain ⟨M,hlim,hsel⟩ := (show Approx m K from ⟨hK,hd⟩).select hv
  exact ⟨M,hlim,hsel.mono fun _ hn => ⟨hn.point,hn.support⟩⟩

end
end Pessimal.Near
