module

public import Packing.GridReduce

@[expose] public section

/- Compactness up to an integral change of periods and a change of origin
within the same grid. No bound on the original basis is assumed. -/
namespace Pessimal.Grid
noncomputable section
open Set Filter Topology Metric

variable {K : Set ℂ} {a b w : ℂ} {r D : ℝ}

private theorem Good.shift (h : Good K a b w) :
    ∃ t : ℂ, Good K a b t ∧ ‖t‖ ≤ ‖a‖+‖b‖ := by
  let n := cellIndex h.rank w
  have hw : w ∈ translate (periodVec a b n) (cell a b) :=
    (mem_translate_cell_iff h.rank).mpr rfl
  obtain ⟨t,ht,he⟩ := hw
  change periodVec a b n + t = w at he
  refine ⟨t,⟨h.rank,h.same,?_⟩,?_⟩
  · intro k
    have hk := h.cross (k-n)
    rw [periodVec_sub,← he] at hk
    rwa [show t+periodVec a b k = periodVec a b n+t+(periodVec a b k-periodVec a b n)
      by abel]
  · obtain ⟨x,hx,y,hy,rfl⟩ := ht
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2.le
    · rw [norm_smul,Real.norm_of_nonneg hy.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hy.2.le

def closedGrids (K : Set ℂ) (r : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {t | r^2 ≤ 2*|det t.1 t.2.1|} ∩
  (⋂ n : Index, ⋂ _ : n ≠ 0, {t | periodVec t.1 t.2.1 n ∉ interior (sym K)}) ∩
  (⋂ n : Index, {t | t.2.2 + periodVec t.1 t.2.1 n ∉ interior K})

theorem grids_closed (K : Set ℂ) (r : ℝ) : IsClosed (closedGrids K r) := by
  refine IsClosed.inter (IsClosed.inter (isClosed_le continuous_const ?_)
    (isClosed_iInter fun n => isClosed_iInter fun _ => ?_)) (isClosed_iInter fun n => ?_)
  · unfold det; fun_prop
  · exact (isOpen_interior (s := sym K)).isClosed_compl.preimage
      (show Continuous (fun t : ℂ × ℂ × ℂ => periodVec t.1 t.2.1 n) by
        unfold periodVec; fun_prop)
  · exact (isOpen_interior (s := K)).isClosed_compl.preimage
      (show Continuous (fun t : ℂ × ℂ × ℂ => t.2.2 + periodVec t.1 t.2.1 n) by
        unfold periodVec; fun_prop)

private theorem Good.bounded (h : Good K a b w) (hr : 0 < r) (hs : ball 0 r ⊆ interior (sym K))
    (hD : |det a b| ≤ D) :
    ∃ x y t : ℂ, (x,y,t) ∈ closedBall 0 (4*D/r) ∩ closedGrids K r ∧ det x y = det a b := by
  obtain ⟨x,y,hg,he,hxy⟩ := h.reduce
  obtain ⟨t,ht,hb⟩ := hg.shift
  have hl (n : Index) (hn : n ≠ 0) : r ≤ ‖periodVec x y n‖ := by
    exact not_lt.mp fun hh => hg.same n hn (hs (by simpa using hh))
  have hx : r ≤ ‖x‖ := by simpa [periodVec] using hl (1,0) (by simp)
  have hy : r ≤ ‖y‖ := by simpa [periodVec] using hl (0,1) (by simp)
  have h1 := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hx (norm_nonneg y)
  have h3 := mul_le_mul_of_nonneg_right hb hr.le
  have h4 := mul_le_mul hx hy hr.le (norm_nonneg x)
  refine ⟨x,y,t,⟨?_,?_⟩,he⟩
  · simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    simp only [le_div_iff₀ hr]
    constructor
    · linarith only [h1,hxy,hD,abs_nonneg (det a b)]
    constructor <;> linarith only [h1,h2,h3,hxy,hD,abs_nonneg (det a b)]
  · simp only [closedGrids,mem_inter_iff,mem_ofPred_eq,mem_iInter]
    exact ⟨⟨by rw [he,sq]; exact h4.trans hxy,ht.same⟩,ht.cross⟩

theorem Good.minimize (h : Good K a b w) (hK : Body K) :
    ∃ x y t, Good K x y t ∧ |det x y| ≤ |det a b| ∧
      ∀ u v s, Good K u v s → |det x y| ≤ |det u v| := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp isOpen_interior 0 hK.zero_mem_interior_sym
  let D := |det a b|
  let T := closedBall (0:ℂ × ℂ × ℂ) (4*D/r) ∩ closedGrids K r
  have hc : IsCompact T := (isCompact_closedBall ..).inter_right (grids_closed ..)
  obtain ⟨x,y,t,hm,he⟩ := h.bounded hr hs (le_refl D)
  have hf : Continuous (fun t : ℂ × ℂ × ℂ => |det t.1 t.2.1|) := by unfold det; fun_prop
  obtain ⟨⟨x',y',t'⟩,hm',hmin⟩ := hc.exists_isMinOn ⟨_,hm⟩ hf.continuousOn
  have hu : |det x' y'| ≤ |det a b| := by
    rw [← he]
    exact isMinOn_iff.mp hmin (x,y,t) hm
  refine ⟨x',y',t',?_,hu,?_⟩
  · have hh := hm'.2
    simp only [closedGrids,mem_inter_iff,mem_ofPred_eq,mem_iInter] at hh
    refine ⟨?_,hh.1.2,hh.2⟩
    have h0 : 0 < |det x' y'| := by linarith only [hh.1.1,sq_pos_of_pos hr]
    exact abs_pos.mp h0
  · intro u v s hg
    rcases le_total D |det u v| with h'|h'
    · exact hu.trans h'
    · obtain ⟨u',v',s',hw,hw'⟩ := hg.bounded hr hs h'
      rw [← hw']
      exact isMinOn_iff.mp hmin (u',v',s') hw

end
end Pessimal.Grid
