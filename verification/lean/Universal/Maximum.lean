module

public import Universal.Derivative

@[expose] public section

/- A compact variational problem in the two half-diameter vectors. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {p q z w v : ℂ} {d : ℝ}

def covObjective (K : Set ℂ) (d : ℝ) (a : ℂ × ℂ) : ℝ :=
  det a.1 a.2 * Real.exp (covArea K a.1 / d + covArea K a.2 / d)

theorem Body.covObjective_continuousOn (hK : Body K) (hs : StrictConvex ℝ K)
    (hd : 0 < d) :
    ContinuousOn (covObjective K d) (sym K ×ˢ sym K) := by
  intro a ha
  have h1 : Tendsto Prod.fst (𝓝[sym K ×ˢ sym K] a) (𝓝[sym K] a.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hu => hu.1)
  have h2 : Tendsto Prod.snd (𝓝[sym K ×ˢ sym K] a) (𝓝[sym K] a.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hu => hu.2)
  have ht := tendsto_det (h1.mono_right nhdsWithin_le_nhds) (h2.mono_right nhdsWithin_le_nhds)
  by_cases h0 : det a.1 a.2 = 0
  · have he : covObjective K d a = 0 := by simp [covObjective,h0]
    change Tendsto (covObjective K d) _ (𝓝 (covObjective K d a))
    rw [he, tendsto_zero_iff_abs_tendsto_zero]
    have hh := ht.abs.mul_const (Real.exp (area K/d+area K/d))
    rw [h0, abs_zero, zero_mul] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    · exact fun _ => abs_nonneg _
    · intro b
      change |det b.1 b.2 * Real.exp _| ≤ |det b.1 b.2| * Real.exp _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Real.exp_le_exp.mpr (add_le_add
        (div_le_div_of_nonneg_right (hK.covArea_le _) hd.le)
        (div_le_div_of_nonneg_right (hK.covArea_le _) hd.le))
  · have hn1 : a.1 ≠ 0 := by
      intro he
      exact h0 (by simp [det,he])
    have hn2 : a.2 ≠ 0 := by
      intro he
      exact h0 (by simp [det,he])
    have h3 := (hK.cov_continuousWithinAt hs ha.1 hn1).tendsto.comp h1
    have h4 := (hK.cov_continuousWithinAt hs ha.2 hn2).tendsto.comp h2
    exact ht.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((h3.div_const d).add (h4.div_const d)))

theorem Body.sym_positive_det (hK : Body K) :
    ∃ z ∈ sym K, ∃ w ∈ sym K, 0 < det z w := by
  have ht (v : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ sym K := by
    have hf : Continuous (fun t : ℝ => t • v) := by fun_prop
    have ha : (0:ℝ) • v ∈ interior (sym K) := by simpa using hK.zero_mem_interior_sym
    exact ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp ha))
  obtain ⟨t, h1, h2, h3⟩ := ((ht 1).and ((ht Complex.I).and eventually_mem_nhdsWithin)).exists
  refine ⟨_,h1,_,h2,?_⟩
  simpa [det] using mul_pos (show 0 < t from h3) (show 0 < t from h3)

theorem Body.exists_covObjective_max (hK : Body K) (hs : StrictConvex ℝ K)
    (hd : 0 < d) :
    ∃ z ∈ sym K, ∃ w ∈ sym K, 0 < det z w ∧
      (∀ u ∈ sym K, det u w * Real.exp (covArea K u / d) ≤
        det z w * Real.exp (covArea K z / d)) ∧
      (∀ u ∈ sym K, det u (-z) * Real.exp (covArea K u / d) ≤
        det w (-z) * Real.exp (covArea K w / d)) := by
  obtain ⟨x,hx,y,hy,hm⟩ := hK.sym_positive_det
  obtain ⟨⟨z,w⟩,⟨hz,hw⟩,hmax⟩ := (hK.sym_compact.prod hK.sym_compact).exists_isMaxOn
    ⟨(x,y),hx,hy⟩ (hK.covObjective_continuousOn hs hd)
  have hbest (u v : ℂ) (hu : u ∈ sym K) (hv : v ∈ sym K) :
      det u v * Real.exp (covArea K u/d) * Real.exp (covArea K v/d) ≤
        det z w * Real.exp (covArea K z/d) * Real.exp (covArea K w/d) := by
    rw [mul_assoc, mul_assoc (det z w), ← Real.exp_add, ← Real.exp_add]
    exact hmax (show (u,v) ∈ sym K ×ˢ sym K from ⟨hu,hv⟩)
  refine ⟨z,hz,w,hw,?_,?_,?_⟩
  · have hp := lt_of_lt_of_le
      (mul_pos (mul_pos hm (Real.exp_pos _)) (Real.exp_pos _)) (hbest x y hx hy)
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hp (Real.exp_pos _).le) (Real.exp_pos _).le
  · intro u hu
    exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp (hbest u w hu hw)
  · intro u hu
    have hc (u : ℂ) : det u (-z) = det z u := by
      simp only [det, Complex.neg_re, Complex.neg_im]
      ring
    rw [hc, hc]
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (covArea K z/d))).mp
    rw [mul_right_comm, mul_right_comm (det z w)]
    exact hbest z u hz hu

end
end Pessimal
