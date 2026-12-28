module

public import Heptagon.Coordinates

@[expose] public section

namespace Heptagon
noncomputable section
open MeasureTheory Real

variable {w : ℝ} {p : Pt} {i j : ℤ} {z : ℂ} {x y : ℝ}

theorem fan_upper (h : (x,y) ∈ fanOpen) {k : ℤ} (hs : sin (k*(2*t)) ≠ 0) :
    x*cos (k*(2*t))-y*sin (k*(2*t)) < x := by
  have low := h.1.1
  change 0 ≤ x at low
  have edge : |y| < x*v/u := by
    rw [show x*v/u = rayWidth x by unfold rayWidth; ring]
    exact h.2
  have bounds := abs_lt.mp edge
  have pos : y*u < x*v := (lt_div_iff₀ u_pos).mp bounds.2
  have neg : -y*u < x*v := (lt_div_iff₀ u_pos).mp (by linarith)
  apply lt_of_mul_lt_mul_right _ u_pos.le
  rcases lt_or_gt_of_ne hs with a|a
  · have e := cos_vertex k
    rw [Real.cos_add] at e
    change u*cos (k*(2*t)) - v*sin (k*(2*t)) ≤ u at e
    linarith [mul_le_mul_of_nonneg_left e low,mul_lt_mul_of_neg_right pos a]
  · have e := cos_vertex_neg k
    rw [Real.cos_add,Real.cos_neg,Real.sin_neg] at e
    change u*cos (k*(2*t)) - -v*sin (k*(2*t)) ≤ u at e
    linarith [mul_le_mul_of_nonneg_left e low,mul_lt_mul_of_pos_right neg a]

theorem fan_interior (h : axes w p i z ∈ fanOpen) : z ∈ openCopy w p := by
  let x := (axes w p i z).1
  let y := (axes w p i z).2
  have inside : Inside 0 x y := by
    have s := scaled_side (div_nonneg h.1.1 u_pos.le) ((div_lt_one u_pos).mpr h.1.2)
      (y:=y) (le_of_lt h.2)
    rw [div_mul_cancel₀ _ u_pos.ne'] at s
    exact s
  rw [openCopy_def]
  intro j
  have step := axes_step w p i (j-i) z
  rw [add_sub_cancel] at step
  rw [step]
  simpa only [zero_add] using inside (j-i)

theorem fan_preferred (hi : i ∈ idx) (hj : j ∈ idx) (ne : i ≠ j)
    (h : axes w p i z ∈ fanOpen) : (axes w p j z).1 < (axes w p i z).1 := by
  have step := axes_step w p i (j-i) z
  rw [add_sub_cancel] at step
  rw [step]
  exact fan_upper h (axes_neq hi hj ne)

theorem fans_disjoint (w : ℝ) (p : Pt) :
    (idx : Set ℤ).PairwiseDisjoint (fun i => axes w p i ⁻¹' fanOpen) := by
  rw [Set.pairwiseDisjoint_iff]
  rintro i hi j hj ⟨z,h1,h2⟩
  by_contra hn
  have a := fan_preferred hi hj hn (show axes w p i z ∈ fanOpen from h1)
  have b := fan_preferred hj hi (Ne.symm hn) (show axes w p j z ∈ fanOpen from h2)
  exact a.not_ge b.le

private theorem fan_width (hp : x*cos (2*t) - y*sin (2*t) ≤ x)
    (hm : x*cos (2*t)+y*sin (2*t) ≤ x) : 0 ≤ x ∧ |y| ≤ rayWidth x := by
  rw [Real.cos_two_mul,Real.sin_two_mul] at hp hm
  change x*(2*u^2-1)-y*(2*v*u) ≤ x at hp
  change x*(2*u^2-1)+y*(2*v*u) ≤ x at hm
  have iden := congrArg (fun k : ℝ => x*k) v_sq
  have left : -y*u ≤ x*v := by
    apply le_of_mul_le_mul_right _ v_pos
    linarith
  have right : y*u ≤ x*v := by
    apply le_of_mul_le_mul_right _ v_pos
    linarith
  constructor
  · exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ x*v) v_pos
  · rw [show rayWidth x = x*v/u by unfold rayWidth; ring,le_div_iff₀ u_pos]
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]; exact right
    · rw [abs_of_nonpos h]; exact left

theorem fans_cover (h : z ∈ closedCopy w p) : ∃ i ∈ idx, axes w p i z ∈ fanClosed := by
  have ne : idx.Nonempty := ⟨0,by norm_num [idx]⟩
  obtain ⟨i,hi,maxim⟩ := Finset.exists_max_image idx (fun j => (axes w p j z).1) ne
  have all (j : ℤ) : (axes w p (i+j) z).1 ≤ (axes w p i z).1 := by
    rw [axes_mod w p (i+j)]
    exact maxim _ (idx_mod _)
  have plus := all 1
  have minus := all (-1)
  rw [axes_step,Int.cast_one,one_mul] at plus
  rw [axes_step,Int.cast_neg,Int.cast_one,neg_one_mul,Real.cos_neg,Real.sin_neg,mul_neg,
    sub_neg_eq_add] at minus
  have e := fan_width plus minus
  exact ⟨i,hi,⟨e.1,h i⟩,e.2⟩

theorem copy_volumes (w : ℝ) (p : Pt) :
    volume (openCopy w p) = ENNReal.ofReal (7*u*v) ∧
    volume (closedCopy w p) = ENNReal.ofReal (7*u*v) := by
  have sum : (∑ _j ∈ idx, ENNReal.ofReal (u*v)) = ENNReal.ofReal (7*u*v) := by
    rw [Finset.sum_const,nsmul_eq_mul,idx_card,mul_assoc (7:ℝ),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7)]
    norm_num
  have lower : ENNReal.ofReal (7*u*v) ≤ volume (openCopy w p) := by
    have le : (⋃ i ∈ idx, axes w p i ⁻¹' fanOpen) ⊆ openCopy w p := by
      intro z hz
      obtain ⟨i,_,h⟩ := Set.mem_iUnion₂.mp hz
      exact fan_interior h
    have eq := measure_biUnion_finset (μ:=volume) (fans_disjoint w p)
      (fun i _ => measurable_fanOpen.preimage (axes_preserves w p i).measurable)
    apply le_trans _ (measure_mono le)
    rw [eq,← sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [(axes_preserves w p i).measure_preimage measurable_fanOpen.nullMeasurableSet,fanOpen_volume]
  have upper : volume (closedCopy w p) ≤ ENNReal.ofReal (7*u*v) := by
    have le : closedCopy w p ⊆ ⋃ i ∈ idx, axes w p i ⁻¹' fanClosed :=
      fun _ hz => by
        obtain ⟨i,hi,h⟩ := fans_cover hz
        exact Set.mem_iUnion₂.mpr ⟨i,hi,h⟩
    apply le_trans ((measure_mono le).trans (measure_biUnion_finset_le _ _)) _
    rw [← sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [(axes_preserves w p i).measure_preimage measurable_fanClosed.nullMeasurableSet,fanClosed_volume]
  have mid := measure_mono (μ:=volume) (copy_subset w p)
  exact ⟨le_antisymm (mid.trans upper) lower,le_antisymm upper (lower.trans mid)⟩

end
end Heptagon
