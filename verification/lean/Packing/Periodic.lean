module

public import Packing.Tiling
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Euclidean density as a genuine limit for an arbitrary motion of the
observation disk. No measurability assumption on the motion is needed. -/
namespace Pessimal
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {a b w : ℂ} {P K : Set ℂ} {R : ℝ}

theorem area_disk (c : ℂ) (hr : 0 ≤ R) : area (closedBall c R) = Real.pi * R^2 := by
  unfold area Measure.real
  rw [Complex.volume_closedBall, ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi,mul_comm]

private theorem radius_limit (t d : ℝ) :
    Tendsto (fun R : ℝ => (1+t/R)^2 * d) atTop (𝓝 d) := by
  have ht : Tendsto (fun R : ℝ => t/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add ht
  simpa using (h1.pow 2).mul (tendsto_const_nhds (x := d))

/-- If bounded translates are disjoint up to null sets, their area fraction
converges to the area of one copy divided by the covolume. -/
theorem periodic_density (h : det a b ≠ 0) (hd : PeriodicClear a b P)
    (hm : MeasurableSet P) (hb : Bornology.IsBounded P) (c : ℝ → ℂ) :
    Tendsto (fun R => fraction (periodicSet a b P) (c R) R)
      atTop (𝓝 (area P / |det a b|)) := by
  obtain ⟨D,hD⟩ := (hb.union (cell_bounded a b)).subset_closedBall 0
  have hp := subset_union_left.trans hD
  have hc := subset_union_right.trans hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (radius_limit (-2*D) _) (radius_limit (2*D) _)
  · filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (2*D)] with R hr hr'
    have hlow := periodic_area_lower h hd hm hp hc (c R) R
    rw [area_disk _ (by linarith : 0 ≤ R-D-D)] at hlow
    rw [fraction,area_disk _ hr.le,le_div_iff₀ (mul_pos Real.pi_pos (pow_pos hr 2))]
    apply le_trans _ hlow
    apply le_of_eq
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-2*D)] with R hr hr'
    have hupp := periodic_area_upper h hd hm hp hc (c R) R
    rw [area_disk _ (by linarith : 0 ≤ R+D+D)] at hupp
    rw [fraction,area_disk _ hr.le,div_le_iff₀ (mul_pos Real.pi_pos (pow_pos hr 2))]
    apply hupp.trans
    apply le_of_eq
    field_simp
    ring

theorem double_sUnion (K : Set ℂ) (a b w : ℂ) :
    ⋃₀ range (doubleCopy K a b w) = periodicSet a b (K ∪ turn w K) := by
  rw [sUnion_range]
  ext z
  simp only [periodicSet,mem_iUnion,translate_union,mem_union]
  constructor
  · rintro ⟨⟨r,n⟩,hz⟩
    cases r
    · exact ⟨n,Or.inl hz⟩
    · exact ⟨n,Or.inr hz⟩
  · rintro ⟨n,hz|hz⟩
    · exact ⟨(false,n),hz⟩
    · exact ⟨(true,n),hz⟩

theorem DoubleClear.aedisjoint (h : DoubleClear K a b w) (hK : Body K)
    {i j : Bool × ℤ × ℤ} (hne : i ≠ j) :
    AEDisjoint volume (doubleCopy K a b w i) (doubleCopy K a b w j) :=
  (hK.doubleCopy a b w i).aedisjoint (hK.doubleCopy a b w j) (h hne)

theorem DoubleClear.periodicClear (h : DoubleClear K a b w) (hK : Body K) :
    PeriodicClear a b (K ∪ turn w K) := by
  intro n m hne
  have hh (r s : Bool) :
      AEDisjoint volume (doubleCopy K a b w (r,n)) (doubleCopy K a b w (s,m)) :=
    h.aedisjoint hK (fun e => hne (congrArg Prod.snd e))
  rw [translate_union, translate_union]
  exact ((hh false false).union_right (hh false true)).union_left
    ((hh true false).union_right (hh true true))

theorem DoubleClear.area_union (h : DoubleClear K a b w) (hK : Body K) :
    area (K ∪ turn w K) = 2 * area K := by
  have hd : AEDisjoint volume K (turn w K) := by
    simpa [doubleCopy] using h.aedisjoint hK (i := (false,0)) (j := (true,0)) (by simp)
  have ht := (hK.turn w).compact
  unfold area
  rw [measureReal_union₀ ht.measurableSet.nullMeasurableSet hd hK.compact.measure_ne_top
    ht.measure_ne_top]
  change area K + area (turn w K) = _
  rw [area_turn,two_mul]
  rfl

theorem DoubleClear.density_limit (h : DoubleClear K a b w) (hK : Body K)
    (hab : det a b ≠ 0) (c : ℝ → ℂ) :
    Tendsto (fun R => fraction (⋃₀ range (doubleCopy K a b w)) (c R) R)
      atTop (𝓝 (2 * area K / |det a b|)) := by
  rw [double_sUnion, ← h.area_union hK]
  have hp := hK.compact.union (hK.turn w).compact
  exact periodic_density hab (h.periodicClear hK) hp.measurableSet hp.isBounded c

theorem DoubleClear.density (h : DoubleClear K a b w) (hK : Body K)
    (hab : det a b ≠ 0) (c : ℝ → ℂ) :
    densityOf (range (doubleCopy K a b w)) c = 2 * area K / |det a b| :=
  (h.density_limit hK hab c).limsup_eq

end
end Pessimal

