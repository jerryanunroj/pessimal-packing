module

public import Averaging.Squares

@[expose] public section

/- Uniform comparison of arbitrary packings with periodic packings.
Only the finitely many grid tiles meeting the enlarged disk are used. -/
namespace Pessimal.Averaging
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical

variable {K : Set ℂ} {S : Set (Set ℂ)} {p : Set ℂ → ℂ} {r s g ρ R : ℝ} {c : ℂ}

theorem empty_family (K : Set ℂ) : Family K ∅ := ⟨by simp,pairwiseDisjoint_empty⟩

theorem empty_periodic : DoublyPeriodic ∅ :=
  ⟨_,_,tile_ne zero_lt_one,by simp⟩

theorem PeriodicBound.nonneg (hb : PeriodicBound K ρ) : 0 ≤ ρ := by
  simpa [densityOf,fraction,area] using hb ∅ (empty_family _) empty_periodic

def tiles (hs : 0 < s) (c : ℂ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (periods (tile_ne hs) c (R + √2 * s)).filter fun n =>
    (tile s (shift s n) ∩ closedBall c R).Nonempty

theorem mem_tiles (hs : 0 < s) {n : ℤ × ℤ} :
    n ∈ tiles hs c R ↔ (tile s (shift s n) ∩ closedBall c R).Nonempty := by
  rw [tiles,Finset.mem_filter,mem_periods]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,hx,hx'⟩ := h
  rw [add_comm R]
  exact (dist_triangle _ x _).trans
    (add_le_add (tile_diam hs (base_mem _ _) hx) (mem_closedBall.mp hx'))

theorem tile_count (hs : 0 < s) (c : ℂ) (R : ℝ) :
    (tiles hs c R).card * s^2 ≤ area (closedBall c (R + √2*s)) := by
  have hi : patch (right s) (up s) (cell (right s) (up s)) (tiles hs c R) ⊆
      closedBall c (R + √2*s) := by
    intro x hx
    obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨y,hy,hy'⟩ := (mem_tiles hs).mp hn
    rw [mem_closedBall,add_comm R]
    exact (dist_triangle x y c).trans
      (add_le_add (tile_diam hs hx hy) (mem_closedBall.mp hy'))
  have h := measureReal_mono hi (isCompact_closedBall _ _).measure_ne_top (μ := volume)
  change area _ ≤ area _ at h
  rwa [patch_cell_area (tile_ne hs),tile_det,abs_of_nonneg (sq_nonneg _)] at h

theorem disk_cover (hp : Marks S p r) (hs : 0 < s) (c : ℂ) (R : ℝ) :
    (⋃₀ S) ∩ closedBall c R ⊆
      ⋃ n ∈ tiles hs c (R+r), ⋃₀ inside S p s (shift s n) := by
  rintro x ⟨⟨A,hA,hx⟩,hx'⟩
  let n := cellIndex (tile_ne hs) (p A)
  have hm : p A ∈ tile s (shift s n) := (mem_translate_cell_iff (tile_ne hs)).mpr rfl
  have hd : p A ∈ closedBall c (R+r) := by
    rw [mem_closedBall,add_comm R]
    exact (dist_triangle _ x c).trans (add_le_add
      ((dist_comm _ _).trans_le (mem_closedBall.mp (hp.bound A hA hx))) (mem_closedBall.mp hx'))
  exact mem_biUnion ((mem_tiles hs).mpr ⟨p A,hm,hd⟩) ⟨A,⟨hA,hm⟩,hx⟩

theorem disk_area_bound (hK : Body K) (hf : Family K S) (hp : Marks S p r)
    (hb : PeriodicBound K ρ) (hs : 0 < s) (hg : 2*r ≤ g) (c : ℂ) (R : ℝ) :
    area ((⋃₀ S) ∩ closedBall c R) ≤
      area (closedBall c (R+r+√2*s)) * (ρ * (s+g)^2 / s^2) := by
  let T := tiles hs c (R+r)
  let W (n : ℤ × ℤ) := ⋃₀ inside S p s (shift s n)
  have hW : IsCompact (⋃ n ∈ T, W n) :=
    T.isCompact_biUnion (fun _ _ => inside_compact hK hf hp _ _)
  calc
    _ ≤ area (⋃ n ∈ T, W n) := measureReal_mono (disk_cover hp hs c R) hW.measure_ne_top
    _ ≤ ∑ n ∈ T, area (W n) := measureReal_biUnion_finset_le T W
    _ ≤ T.card * (ρ * (s+g)^2) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ (fun _ _ => square_area_bound hK hf hp hb hs hg _)
    _ = (T.card * s^2) * (ρ * (s+g)^2 / s^2) := by
      rw [mul_assoc,mul_div_cancel₀ _ (pow_pos hs 2).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (tile_count hs c (R+r))
      (div_nonneg (mul_nonneg hb.nonneg (sq_nonneg _)) (sq_nonneg _))

theorem disk_bound (hK : Body K) (hf : Family K S) (hp : Marks S p r)
    (hb : PeriodicBound K ρ) (hs : 0 < s) (hg : 2*r ≤ g) (c : ℂ) (hR : 0 < R) :
    fraction (⋃₀ S) c R ≤ ρ * (1+g/s)^2 * (1+r/R+√2*s/R)^2 := by
  have h := disk_area_bound hK hf hp hb hs hg c R
  have hh := add_nonneg (add_nonneg hR.le hp.nonneg) (mul_nonneg (Real.sqrt_nonneg 2) hs.le)
  rw [area_disk c hh] at h
  rw [fraction,area_disk c hR.le,div_le_iff₀ (mul_pos Real.pi_pos (pow_pos hR 2))]
  refine h.trans_eq ?_
  field_simp

/-- With side length √R the estimate specializes to the exact disk
factor in the article by taking r = 1 and g = 4. -/
theorem sqrt_bound (hK : Body K) (hf : Family K S) (hp : Marks S p r)
    (hb : PeriodicBound K ρ) (hg : 2*r ≤ g) (c : ℂ) (hR : 0 < R) :
    fraction (⋃₀ S) c R ≤ ρ * (1+g/√R)^2 * (1+r/R+√(2/R))^2 := by
  have hr := Real.sqrt_pos_of_pos hR
  have he : √2 * √R / R = √(2/R) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),div_eq_div_iff hR.ne' hr.ne']
    rw [mul_assoc,← pow_two,Real.sq_sqrt hR.le]
  rw [← he]
  exact disk_bound hK hf hp hb hr hg c hR

theorem factor_limit (ρ g r : ℝ) :
    Tendsto (fun R : ℝ => ρ * (1+g/√R)^2 * (1+r/R+√(2/R))^2) atTop (𝓝 ρ) := by
  have h₁ : Tendsto (fun R : ℝ => g/√R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h₂ : Tendsto (fun R : ℝ => r/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₃ : Tendsto (fun R : ℝ => 2/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := tendsto_const_nhds (f := (atTop : Filter ℝ)) (x := (1:ℝ))
  simpa using ((tendsto_const_nhds (x := ρ)).mul ((h.add h₁).pow 2)).mul
    (((h.add h₂).add h₃.sqrt).pow 2)

/-- Any upper bound for periodic packings holds for all packings, with
no restriction on the motion of the observation disk. -/
theorem PeriodicBound.all (hb : PeriodicBound K ρ) (hK : Body K) (hs : Family K S)
    (c : ℝ → ℂ) : densityOf S c ≤ ρ := by
  obtain ⟨p,r,hp⟩ := marks_exists hK hs
  have ht := factor_limit ρ (2*r) r
  have he : IsCoboundedUnder (· ≤ ·) atTop (fun R => fraction (⋃₀ S) (c R) R) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall (fun R => fraction_nonneg (⋃₀ S) (c R) R)).frequently
  apply le_trans _ ht.limsup_eq.le
  apply limsup_le_limsup _ he ht.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact sqrt_bound hK hs hp hb le_rfl (c R) hR

theorem PeriodicBound.global (hb : PeriodicBound K ρ) (hK : Body K) :
    packingDensity K ≤ ρ := by
  apply csSup_le
  · exact ⟨_,∅,empty_family _,rfl⟩
  · rintro _ ⟨T,ht,rfl⟩
    exact hb.all hK ht _

end
end Pessimal.Averaging
