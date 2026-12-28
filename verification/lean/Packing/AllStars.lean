module

public import Packing.Deficit

@[expose] public section

/- Strict inequalities cannot recur periodically at optimal density.
The flag count on a large finite square pays only a boundary-sized error. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set Metric
open scoped Classical

variable {a b : ℂ} {A : PlanePacking} {D R : ℝ}

theorem period_multiple (a b : ℂ) (k : ℕ) (n : ℤ × ℤ) :
    periodVec a b (k • n) = (k:ℝ) • periodVec a b n := by
  rw [Nat.cast_smul_eq_nsmul]
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,succ_nsmul,periodVec_add,ih]

private theorem separated_subgroup (h : det a b ≠ 0) :
    ∃ k : ℕ, ∀ i j : ℤ × ℤ, i ≠ j → 8 < ‖periodVec a b (k • j) - periodVec a b (k • i)‖ := by
  let L := (coords h).toContinuousLinearMap
  obtain ⟨k,hk⟩ := exists_nat_gt (8 * ‖L‖)
  refine ⟨k,?_⟩
  intro i j hne
  let n := j-i
  have hn : n ≠ 0 := sub_ne_zero.mpr hne.symm
  have h0 : 1 ≤ ‖L (periodVec a b n)‖ := by
    change 1 ≤ ‖coords h (periodVec a b n)‖
    rw [coords_periodVec]
    by_cases h1 : n.1 = 0
    · have h2 : n.2 ≠ 0 := fun e => hn (Prod.ext h1 e)
      apply le_trans _ (Complex.abs_im_le_norm _)
      change 1 ≤ |(n.2:ℝ)|
      exact_mod_cast (show 1 ≤ |n.2| from Int.one_le_abs h2)
    · apply le_trans _ (Complex.abs_re_le_norm _)
      change 1 ≤ |(n.1:ℝ)|
      exact_mod_cast (show 1 ≤ |n.1| from Int.one_le_abs h1)
  have hs : 1 ≤ ‖L‖ * ‖periodVec a b n‖ := h0.trans (L.le_opNorm _)
  have hv : 0 < ‖periodVec a b n‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hs) (norm_nonneg _)
  rw [← periodVec_sub,← nsmul_sub,period_multiple,norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg k)]
  change 8 < k * ‖periodVec a b n‖
  linarith only [hs,mul_lt_mul_of_pos_right hk hv]

theorem separated_translates (h : det a b ≠ 0) (p : Pt) :
    ∃ k : ℕ, ∀ i j : ℤ × ℤ, i ≠ j →
      64 < d2 (liftPt a b (k • i) p) (liftPt a b (k • j) p) := by
  obtain ⟨k,hk⟩ := separated_subgroup h
  refine ⟨k,?_⟩
  intro i j hne
  rw [d2_complex,liftPt_asC,liftPt_asC,add_sub_add_right_eq_sub]
  exact lt_of_eq_of_lt (by norm_num : (64:ℝ) = 8^2)
    (pow_lt_pow_left₀ (hk _ _ hne) (by norm_num) (by norm_num))

private theorem square_multiple {z : ℂ} (hz : z ∈ square 0 R) (k : ℕ) :
    (k:ℝ) • z ∈ square 0 (k*R) := by
  rw [square_zero_mem_iff] at hz ⊢
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,Nat.abs_cast]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg _)⟩

private theorem large_window {ε H : ℝ} (he : 0 < ε) (hH : 0 < H) (hd : 0 ≤ D) (k : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧
      let R := (k:ℝ)*(x+D)+2*D+4
      12*H*((R+4)^2-(R-2*D)^2) < 4*x^2*ε := by
  let C := 12*H*(2*D+4)*(2*(k:ℝ)+2*k*D+2*D+12)
  obtain ⟨x,hx⟩ := exists_gt (max 1 (C / (4*ε)))
  have hx1 := (le_max_left _ _).trans_lt hx
  have hx0 := zero_lt_one.trans hx1
  have hx' := (div_lt_iff₀ (show 0 < 4*ε by positivity)).mp ((le_max_right _ _).trans_lt hx)
  refine ⟨x,hx1.le,?_⟩
  dsimp only
  have hn : 0 ≤ 12*H*(2*D+4)*(2*k*D+2*D+12) := by positivity
  have hm := mul_nonneg hn (sub_nonneg.mpr hx1.le)
  unfold C at hx'
  linarith only [hm,mul_lt_mul_of_pos_right hx' hx0]


/-- Every center has a tight triangle, and every outgoing edge to a center
closer than 2 has a tight counterclockwise triangle on that side. -/
theorem Periods.all_stars (budget : LocalBudget) (ha : Periods A a b) {c : ℝ → ℂ}
    (hopt : Pessimal.densityOf (copies A) c = density)
    (p : Pt) (hp : p ∈ A.centers) : Star A p := by
  by_contra hn
  obtain ⟨ε,hε,hε',he⟩ := ha.gap_size p
  obtain ⟨k,hk⟩ := separated_translates ha.indep p
  obtain ⟨D,hD⟩ := ((cell_bounded a b).union (finite_singleton p.asC).isBounded).subset_closedBall 0
  have hpD := hD (mem_union_right _ (mem_singleton p.asC))
  have hc : cell a b ⊆ square 0 D := (subset_union_left.trans hD).trans disk_in_square
  have hd := (dist_nonneg (x := p.asC) (y := 0)).trans (mem_closedBall.mp hpD)
  have hdet := abs_pos.mpr ha.indep
  obtain ⟨x,hx,hlarge⟩ := large_window hε hdet hd k
  let R := (k:ℝ)*(x+D)+2*D+4
  have hx0 := zero_le_one.trans hx
  have hR : 2*D ≤ R := by
    unfold R
    linarith [mul_nonneg (Nat.cast_nonneg k) (add_nonneg hx0 hd)]
  let T := sqPeriods ha.indep (x+D)
  let f := fun n => liftPt a b (k • n) p
  have inside (i : ℤ × ℤ) (hi : i ∈ T) : InSquare (R-4) (f i) := by
    have hs := square_multiple ((mem_sqPeriods ha.indep).mp hi) k
    have hh := square_add hs (disk_in_square hpD)
    rw [inSquare_origin_iff]
    unfold f
    rw [liftPt_asC,period_multiple]
    have he : (k:ℝ)*(x+D)+D ≤ R-4 := by unfold R; linarith
    exact ⟨hh.1.trans he,hh.2.trans he⟩
  have hb (i : ℤ × ℤ) (_ : i ∈ T) : ¬ Star A (f i) := by
    intro hi
    have hg := hi.lift ha (-(k • i))
    unfold f at hg
    rw [liftPt_comp,neg_add_cancel,liftPt_zero] at hg
    exact hn hg
  have hdef := separated_deficit budget hε hε' (show 0 ≤ R by linarith) f
    (U := T) (fun i _ j _ => hk i j) inside (fun _ _ => ha.mem _ _ hp)
    hb (fun _ _ => he _)
  have hcount := ha.count_lower hopt hc hR
  have ht : 4*x^2 ≤ (T.card:ℝ) * |det a b| := by
    have ht' := sqPeriods_count ha.indep hc (R := x+D) (by linarith)
    rwa [add_sub_cancel_right] at ht'
  change 12 * |det a b| * ((R+4)^2-(R-2*D)^2) < 4*x^2*ε at hlarge
  linarith only [hlarge,mul_le_mul_of_nonneg_right hdef hdet.le,
    mul_le_mul_of_nonneg_right hcount hdet.le,mul_le_mul_of_nonneg_right ht hε.le]

end
end Pessimal.Seven

