module

public import Packing.GridSupport

@[expose] public section

/- The affine deformation decreases area to second order. Compactness of
the two forbidden sets makes the contact inequalities sufficient for all
sufficiently small positive parameters. -/
namespace Pessimal.Grid
noncomputable section
open Set Filter Topology Metric
open scoped ComplexConjugate

variable {K : Set ℂ} {a b w u d : ℂ}

private theorem bounded_preimage {t R : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hu : t*‖u‖ < 1/2) (x : ℂ) (hv : ‖vary u d t x‖ ≤ R) :
    ‖x‖ ≤ 2 * (R + ‖d‖) := by
  have h := norm_sub_le (vary u d t x) (t • (u * conj x + d))
  rw [vary,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ht] at h
  have h1 := norm_add_le (u * conj x) d
  rw [norm_mul,Complex.norm_conj] at h1
  unfold vary at hv
  linarith only [hv,h,mul_le_mul_of_nonneg_left h1 ht,
    mul_le_mul_of_nonneg_right hu.le (norm_nonneg x),
    mul_le_mul_of_nonneg_right ht'.le (norm_nonneg d)]

private theorem small (u : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ t*‖u‖ < 1/2 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, t*‖u‖ < 1/2 :=
    ((show Continuous (fun t : ℝ => t*‖u‖) by fun_prop).tendsto 0).eventually_lt_const
      (by norm_num)
  exact eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds zero_lt_one).and he).filter_mono nhdsWithin_le_nhds)

private theorem avoid (hd : det a b ≠ 0) (hK : IsCompact K) (P : Index → Prop)
    (hc : ∀ n, P n → w + periodVec a b n ∈ K →
      ∀ t : ℝ, 0 ≤ t → vary u d t (w+periodVec a b n) ∉ interior K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n, P n → vary u d t (w + periodVec a b n) ∉ interior K := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  let T := {n | periodVec a b n ∈ closedBall (-w) (2*(R+‖d‖))}
  have hT : T.Finite := finite_periods hd _ _
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n ∈ T, P n →
      vary u d t (w+periodVec a b n) ∉ interior K := by
    apply hT.eventually_all.mpr
    intro n _
    by_cases hn : P n
    · by_cases hw : w+periodVec a b n ∈ K
      · filter_upwards [small u] with t ht _ using hc n hn hw t ht.1.le
      · have ho : ∀ᶠ t : ℝ in 𝓝 0, vary u d t (w+periodVec a b n) ∉ K :=
          (hK.isClosed.isOpen_compl.preimage
            (show Continuous (fun t => vary u d t (w+periodVec a b n)) by
              unfold vary; fun_prop)).mem_nhds (by simpa [vary] using hw)
        filter_upwards [ho.filter_mono nhdsWithin_le_nhds] with t ht _ h
        exact ht (interior_subset h)
    · exact Eventually.of_forall fun _ hh => False.elim (hn hh)
  filter_upwards [he,small u] with t ht hs n hn hx
  have hv := hR (interior_subset hx)
  rw [mem_closedBall,dist_zero_right] at hv
  have hb := bounded_preimage hs.1.le hs.2.1 hs.2.2 _ hv
  apply ht n _ hn hx
  change periodVec a b n ∈ closedBall (-w) _
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,add_comm]
  exact hb

private theorem vary_period (u d : ℂ) (t : ℝ) (w a b : ℂ) (n : Index) :
    vary u d t (w + periodVec a b n) =
    vary u d t w + periodVec (vary u 0 t a) (vary u 0 t b) n := by
  unfold vary periodVec
  rw [map_add,map_add,RCLike.conj_smul,RCLike.conj_smul]
  simp only [Complex.real_smul]
  ring

theorem vary_det (u : ℂ) (t : ℝ) (a b : ℂ) :
    det (vary u 0 t a) (vary u 0 t b) = (1 - (t*‖u‖)^2)*det a b := by
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [det,vary]
  ring

theorem Good.shrink (h : Good K a b w) (hK : Body K) (hf : Free K a b) :
    ∃ x y s, Good K x y s ∧ |det x y| < |det a b| := by
  obtain ⟨u,d,hu,hc⟩ := hf.outward h hK
  have hc1 := avoid (u := u) (d := 0) (w := 0) h.rank hK.sym_compact (· ≠ 0)
    (fun n hn hx => (hf n hn (by simpa using hx)).elim)
  have hc2 := avoid h.rank hK.compact (fun _ => True) (fun n _ => hc n)
  obtain ⟨t,⟨ht,_,ht'⟩,h1,h2⟩ := ((small u).and (hc1.and hc2)).exists
  have hp := mul_pos ht (norm_pos_iff.mpr hu)
  have hp' : 0 < 1 - (t*‖u‖)^2 := by
    linarith only [mul_lt_mul_of_pos_right ht' hp,ht']
  have hlt : 1 - (t*‖u‖)^2 < 1 := sub_lt_self _ (sq_pos_of_pos hp)
  refine ⟨vary u 0 t a,vary u 0 t b,vary u d t w,⟨?_,?_,?_⟩,?_⟩
  · rw [vary_det]
    exact mul_ne_zero hp'.ne' h.rank
  · intro n hn
    have hi := h1 n hn
    rw [vary_period,show vary u 0 t 0 = 0 by simp [vary],zero_add] at hi
    exact hi
  · intro n
    rw [← vary_period]
    exact h2 n trivial
  · rw [vary_det,abs_mul,abs_of_pos hp']
    exact mul_lt_of_lt_one_left (abs_pos.mpr h.rank) hlt

end
end Pessimal.Grid
