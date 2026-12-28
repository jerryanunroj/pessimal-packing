module

public import Packing.Continuity
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

namespace Pessimal
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {K L : Set ℂ} {z : ℂ} {ε : ℝ}

/-- Separate an exterior point by a closed disk containing the body.
The nearest-point inequality gives a supporting line. Moving the disk
center far enough along its inward normal gives the strict exclusion. -/
theorem Body.separating_disk (hK : Body K) (hz : z ∉ K) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ K ⊆ closedBall c r ∧ z ∉ closedBall c r := by
  obtain ⟨p,hp,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (hK.interior_nonempty.mono interior_subset) hK.compact.isComplete hK.convex z
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hK.convex hp).mp he
  obtain ⟨R,hR,hb⟩ := hK.compact.isBounded.subset_closedBall_lt 0 p
  have hd : 0 < ‖z-p‖^2 := pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (by rintro rfl; contradiction))) _
  let t := R^2 / ‖z-p‖^2
  have ht : 0 < t := div_pos (pow_pos hR _) hd
  have ht' : t * ‖z-p‖^2 = R^2 := div_mul_cancel₀ _ hd.ne'
  let c := p - t • (z-p)
  let r := Real.sqrt (R^2 + t^2 * ‖z-p‖^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr' : r^2 = R^2 + t^2 * ‖z-p‖^2 := Real.sq_sqrt (by positivity)
  refine ⟨c,r,hr,?_,?_⟩
  · intro x hx
    have hx' : ‖x-p‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hb hx
    rw [mem_closedBall,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    rw [hr',show x-c = t • (z-p) + (x-p) by unfold c; abel,norm_add_sq_real,
      real_inner_smul_left,norm_smul,Real.norm_of_nonneg ht.le,mul_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx' 2,
      mul_nonpos_of_nonneg_of_nonpos ht.le (hs x hx)]
  · rw [mem_closedBall,dist_eq_norm,not_le]
    apply (sq_lt_sq₀ hr.le (norm_nonneg _)).mp
    rw [hr',show z-c = (1+t) • (z-p) by rw [add_smul,one_smul]; unfold c; abel,
      norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t),mul_pow]
    linarith only [ht',hd,sq_nonneg R]

def disks (F : Finset (ℂ × ℝ)) : Set ℂ := ⋂ d ∈ F, closedBall d.1 d.2

theorem mem_disks {F : Finset (ℂ × ℝ)} :
    z ∈ disks F ↔ ∀ d ∈ F, z ∈ closedBall d.1 d.2 := by
  simp only [disks,mem_iInter]

theorem disks_strict (F : Finset (ℂ × ℝ)) : StrictConvex ℝ (disks F) := by
  induction F using Finset.induction_on with
  | empty => simpa [disks] using (strictConvex_univ : StrictConvex ℝ (univ : Set ℂ))
  | @insert d F _ ih =>
    have he : disks (insert d F) = closedBall d.1 d.2 ∩ disks F := by
      ext x
      simp [mem_disks]
    rw [he]
    exact (strictConvex_closedBall ℝ _ _).inter ih

theorem disks_compact {F : Finset (ℂ × ℝ)} (hne : F.Nonempty) : IsCompact (disks F) := by
  obtain ⟨d,hd⟩ := hne
  have hc : IsClosed (disks F) := isClosed_iInter (fun _ => isClosed_iInter
    (fun _ => isClosed_closedBall))
  exact (isCompact_closedBall d.1 d.2).of_isClosed_subset hc (fun _ hx => mem_disks.mp hx d hd)

/-- Finite intersections of disks give strict outer approximations in
every prescribed open neighborhood. -/
theorem Body.outer_in_open (hK : Body K) (hL : IsOpen L) (hKL : K ⊆ L) :
    ∃ F : Finset (ℂ × ℝ), F.Nonempty ∧ (∀ d ∈ F, 0 < d.2) ∧
      Body (disks F) ∧ StrictConvex ℝ (disks F) ∧ K ⊆ disks F ∧ disks F ⊆ L := by
  obtain ⟨R,hR,hb⟩ := hK.compact.isBounded.subset_closedBall_lt 0 0
  let D := {d : ℂ × ℝ | 0 < d.2 ∧ K ⊆ closedBall d.1 d.2}
  let U := fun d : ℂ × ℝ => (closedBall d.1 d.2)ᶜ
  have hc : closedBall (0:ℂ) R \ L ⊆ ⋃ d ∈ D, U d := by
    intro z hz
    obtain ⟨c,r,hr,h₁,h₂⟩ := hK.separating_disk (fun h => hz.2 (hKL h))
    exact mem_iUnion₂.mpr ⟨(c,r),⟨hr,h₁⟩,h₂⟩
  obtain ⟨S,hs,hfin,hcov⟩ := ((isCompact_closedBall _ _).diff hL).elim_finite_subcover_image
    (fun d _ => isClosed_closedBall.isOpen_compl) hc
  let F := insert ((0:ℂ),R) hfin.toFinset
  have hf : F.Nonempty := Finset.insert_nonempty _ _
  have hf' (d) (hd : d ∈ F) : d ∈ D := by
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact ⟨hR,hb⟩
    · exact hs (hfin.mem_toFinset.mp h)
  have hi : K ⊆ disks F :=
    fun _ hx => mem_disks.mpr (fun d hd => (hf' d hd).2 hx)
  refine ⟨F,hf,fun d hd => (hf' d hd).1,
    ⟨disks_compact hf,(disks_strict F).convex,hK.interior_nonempty.mono (interior_mono hi)⟩,
    disks_strict F,hi,?_⟩
  intro z hz
  by_contra hn
  have hh : z ∈ closedBall 0 R := mem_disks.mp hz _ (Finset.mem_insert_self _ _)
  obtain ⟨d,hd,hz'⟩ := mem_iUnion₂.mp (hcov ⟨hh,hn⟩)
  exact hz' (mem_disks.mp hz d (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hd)))

theorem Body.outer_disks (hK : Body K) (he : 0 < ε) :
    ∃ F : Finset (ℂ × ℝ), F.Nonempty ∧ (∀ d ∈ F, 0 < d.2) ∧
      Body (disks F) ∧ StrictConvex ℝ (disks F) ∧ K ⊆ disks F ∧
      disks F ⊆ thickening ε K ∧ hausdorffDist K (disks F) ≤ ε := by
  obtain ⟨F,hf,hpos,hb,hs,hi,ho⟩ := hK.outer_in_open isOpen_thickening (self_subset_thickening he K)
  refine ⟨F,hf,hpos,hb,hs,hi,ho,hausdorffDist_le_of_mem_dist he.le ?_ ?_⟩
  · exact fun x hx => ⟨x,hi hx,by simpa using he.le⟩
  · intro x hx
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp (ho hx)
    exact ⟨y,hy,hd.le⟩

theorem Body.outer_sequence (hK : Body K) :
    ∃ F : ℕ → Finset (ℂ × ℝ),
      (∀ n, (F n).Nonempty ∧ (∀ d ∈ F n, 0 < d.2) ∧ Body (disks (F n)) ∧
        StrictConvex ℝ (disks (F n)) ∧ K ⊆ disks (F n)) ∧
      Tendsto (fun n => hausdorffDist K (disks (F n))) atTop (𝓝 0) ∧
      Tendsto (fun n => area (disks (F n))) atTop (𝓝 (area K)) ∧
      Tendsto (fun n => delta (disks (F n))) atTop (𝓝 (delta K)) := by
  have h (n : ℕ) := hK.outer_disks (show 0 < 1/((n:ℝ)+1) by positivity)
  choose F hF using h
  have hb (n) := (hF n).2.2.1
  have ht : Tendsto (fun n => hausdorffDist K (disks (F n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => hausdorffDist_nonneg)
      (fun n => (hF n).2.2.2.2.2.2)
  refine ⟨F,?_,ht,hK.area_tendsto hb ht,hK.delta_tendsto hb ht⟩
  intro n
  obtain ⟨hne,hr,_,hs,hi,_⟩ := hF n
  exact ⟨hne,hr,hb n,hs,hi⟩

/-- The article's passage to general bodies using only the bound for
finite disk intersections. -/
theorem bound_from_disks {r : ℝ}
    (h : ∀ F : Finset (ℂ × ℝ), F.Nonempty → (∀ d ∈ F, 0 < d.2) →
      Body (disks F) → r * delta (disks F) ≤ area (disks F))
    (K : Set ℂ) (hK : Body K) : r * delta K ≤ area K := by
  obtain ⟨F,hF,_,ha,hd⟩ := hK.outer_sequence
  refine le_of_tendsto_of_tendsto' (hd.const_mul r) ha ?_
  exact fun n => h _ (hF n).1 (hF n).2.1 (hF n).2.2.1

theorem universal_from_strict_outer
    (h : ∀ K : Set ℂ, Body K → StrictConvex ℝ K → 44 / 25 * delta K ≤ area K)
    (K : Set ℂ) (hK : Body K) : 44 / 25 * delta K ≤ area K :=
  bound_from_disks (fun F _ _ hf => h _ hf (disks_strict F)) K hK

end
end Pessimal
