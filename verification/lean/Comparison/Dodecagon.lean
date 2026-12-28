module

public import Comparison.Disk
public import Universal.FanCover
import Mathlib.Tactic.FinCases

@[expose] public section

/- The polygon counted by the comparison in the unit disk. Exact
coordinates identify the seven horizontal rows, and rotations prove
the polygon is regular. -/
namespace Pessimal.Comparison.Disk
noncomputable section
open Set Complex MeasureTheory Filter

def step : ℂ := ⟨Real.sqrt 3/2,1/2⟩

def vertex : Fin 12 → ℂ
  | 0 => 1
  | 1 => step
  | 2 => ⟨1/2,Real.sqrt 3/2⟩
  | 3 => I
  | 4 => top
  | 5 => ⟨-Real.sqrt 3/2,1/2⟩
  | 6 => -1
  | 7 => ⟨-Real.sqrt 3/2,-1/2⟩
  | 8 => bottom
  | 9 => -I
  | 10 => ⟨1/2,-Real.sqrt 3/2⟩
  | 11 => ⟨Real.sqrt 3/2,-1/2⟩

def dodecagon : Set ℂ := convexHull ℝ (range vertex)

private theorem step_exp : step = cexp (((Real.pi/6:ℝ):ℂ)*I) := by
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re,Real.cos_pi_div_six]
    rfl
  · rw [exp_ofReal_mul_I_im,Real.sin_pi_div_six]
    rfl

private theorem advance (i : Fin 12) : vertex (i+1) = vertex i * step := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> apply Complex.ext <;>
    norm_num [vertex,step,top,bottom] <;> linarith only [hs]

private theorem next_index (i : Fin 11) : i.succ = i.castSucc + 1 := by
  exact (by decide : ∀ j : Fin 11, j.succ = j.castSucc + 1) i

theorem vertex_add (i j : Fin 12) : vertex (i+j) = vertex i * vertex j := by
  induction j using Fin.induction with
  | zero => rw [add_zero,show vertex 0 = 1 from rfl,mul_one]
  | succ j ih => rw [next_index,← add_assoc,advance,ih,advance,mul_assoc]

theorem vertex_pow (i : Fin 12) : vertex i = step ^ i.val := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero,pow_zero]; rfl
  | succ j ih =>
    rw [Fin.val_succ,pow_succ,next_index,advance,ih,Fin.val_castSucc]

theorem regular (i : Fin 12) :
    vertex i = cexp (((2*Real.pi*i.val/12:ℝ):ℂ)*I) := by
  rw [vertex_pow,step_exp,← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem vertex_norm (i : Fin 12) : ‖vertex i‖ = 1 := by
  rw [regular,norm_exp_ofReal_mul_I]

theorem vertex_mem (i : Fin 12) : vertex i ∈ dodecagon :=
  subset_convexHull ℝ _ (mem_range_self _)

theorem inscribed : dodecagon ⊆ disk :=
  convexHull_min (range_subset_iff.mpr (fun i => mem_iff.mpr (vertex_norm i).le)) body.convex

private theorem center_mem : (0:ℂ) ∈ dodecagon := by
  have h := (convex_convexHull ℝ (range vertex)) (vertex_mem 0) (vertex_mem 6)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change (1/2:ℝ) • (1:ℂ) + (1/2:ℝ) • (-(1:ℂ)) ∈ dodecagon at h
  simpa using h

private def height (i : Fin 12) (x : ℂ) := Cap.side (vertex i) (vertex (i+1)) x

private theorem height_zero (i : Fin 12) : height i 0 = 1/2 := by
  unfold height
  rw [← Cap.side_cycle,Cap.side,sub_zero,sub_zero,advance]
  have h := det_mul (vertex_norm i) 1 step
  rw [mul_one] at h
  rw [h]
  simp [det,step]

private theorem positive_first {j : Fin 12} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    0 < Cap.side 1 step (vertex j) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hl : 1 < Real.sqrt 3 := by nlinarith only [Real.sqrt_nonneg 3,hs]
  have hu : Real.sqrt 3 < 2 := by nlinarith only [hs,hl]
  fin_cases j
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  all_goals norm_num [Cap.side,det,step,vertex,top,bottom]
  all_goals linarith only [hs,hl,hu]

private theorem positive {i j : Fin 12} (h : j ≠ i) (h' : j ≠ i+1) :
    0 < height i (vertex j) := by
  have h0 : j-i ≠ 0 := sub_ne_zero.mpr h
  have h1 : j-i ≠ 1 := fun e => h' ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _))
  have he : height i (vertex j) = Cap.side 1 step (vertex (j-i)) := by
    have hh := det_mul (vertex_norm i) (step-1) (vertex (j-i)-1)
    rw [mul_sub,mul_sub,← vertex_add,add_sub_cancel,mul_one,← advance] at hh
    exact hh
  rw [he]
  exact positive_first h0 h1

private theorem nonneg (i j : Fin 12) : 0 ≤ height i (vertex j) := by
  by_cases h : j = i
  · rw [h,height,Cap.side_start]
  by_cases h' : j = i+1
  · rw [h',height,Cap.side_end]
  exact (positive h h').le

private theorem strict {i j : Fin 12} (h : j ≠ i) :
    Cap.Inner (vertex i) (vertex (i+1)) (vertex j) (vertex (j+1)) := by
  refine ⟨nonneg i j,nonneg i (j+1),?_⟩
  by_cases h' : j = i+1
  · subst j
    exact Or.inr (positive ((by decide : ∀ i : Fin 12, i+1+1 ≠ i) i)
      ((by decide : ∀ i : Fin 12, i+1+1 ≠ i+1) i))
  · exact Or.inl (positive h h')

private theorem inside (i : Fin 12) {x : ℂ} (hx : x ∈ dodecagon) : 0 ≤ height i x :=
  convexHull_min (range_subset_iff.mpr (nonneg i)) (Cap.side_convex _ _) hx

private theorem center_height (i : Fin 12) : 0 < height i 0 := by
  rw [height_zero]
  norm_num

private def wedge (i : Fin 12) := tri 0 (vertex i) (vertex (i+1))

private theorem disjoint : Pairwise (Function.onFun Disjoint wedge) := by
  intro i j h
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,_,hs,hu⟩ := Cap.triangle_ratio hx
  obtain ⟨t,_,ht,hv⟩ := Cap.triangle_ratio hy
  have h1 := (mul_lt_mul_iff_left₀ (center_height j)).mp ((hu _ _ (strict h)).trans_eq ht)
  have h2 := (mul_lt_mul_iff_left₀ (center_height i)).mp ((hv _ _ (strict h.symm)).trans_eq hs)
  exact h1.not_ge h2.le

private theorem wedges_cover : (⋃ i, wedge i) =ᵐ[volume] dodecagon := by
  have hg : ∀ᵐ x : ℂ ∂volume, ∀ i : Fin 12,
      height i x ≠ 0 ∧ Cap.side 0 (vertex i) x ≠ 0 ∧ Cap.side 0 (vertex (i+1)) x ≠ 0 :=
    ae_all_iff.mpr fun i => Cap.ordinary (center_height i)
  filter_upwards [hg] with x hgen
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact tri_subset (convex_convexHull ℝ _) center_mem (vertex_mem i) (vertex_mem _) hi
  intro hx
  obtain ⟨i,_,hm⟩ := Finset.exists_min_image Finset.univ (fun j => height j x / height j 0)
    Finset.univ_nonempty
  let j := i-1
  have he : j+1 = i := sub_add_cancel i 1
  have hj : 0 < Cap.side (vertex j) (vertex i) 0 := by
    simpa only [height,he] using center_height j
  have hc : 0 < Cap.side (vertex j) (vertex i) (vertex (i+1)) := by
    have h1 : i+1 ≠ j := (by decide : ∀ i : Fin 12, i+1 ≠ i-1) i
    have h2 : i+1 ≠ j+1 := by rw [he]; exact (by decide : ∀ i : Fin 12, i+1 ≠ i) i
    simpa only [height,he] using positive h1 h2
  have hd : 0 < height (i+1) (vertex i) :=
    positive ((by decide : ∀ i : Fin 12, i ≠ i+1) i) ((by decide : ∀ i : Fin 12, i ≠ i+1+1) i)
  have hm' : height i x / height i 0 ≤
      Cap.side (vertex j) (vertex i) x / Cap.side (vertex j) (vertex i) 0 := by
    simpa only [height,he] using hm j (Finset.mem_univ _)
  obtain ⟨hu,hv,hw⟩ := hgen i
  exact mem_iUnion.mpr ⟨i,Cap.triangle_selection (center_height i) hj (center_height (i+1))
    hc hd (lt_of_le_of_ne (inside i hx) hu.symm) hv hw hm' (hm _ (Finset.mem_univ _))⟩

theorem dodecagon_area : area dodecagon = 3 := by
  have hw (i : Fin 12) : area (wedge i) = 1/4 := by
    have ha : 2 * area (wedge i) = |height i 0| := by
      unfold wedge
      rw [tri_area,← show Cap.side 0 (vertex i) (vertex (i+1)) = height i 0 from
        Cap.side_cycle _ _ _]
      rfl
    rw [height_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at ha
    linarith
  have hsum : area dodecagon = ∑ i, area (wedge i) :=
    (measureReal_congr wedges_cover).symm.trans
      (measureReal_iUnion_fintype disjoint (fun _ => tri_measurable_all _ _ _)
        (fun _ => tri_finite _ _ _))
  rw [hsum]
  norm_num [hw]

theorem disk_gap : area disk - area dodecagon = Real.pi - 3 :=
  congrArg₂ (· - ·) area_eq dodecagon_area


private theorem narrow {z : ℂ} {t : ℝ} (h : Row disk z t)
    (hz : 1/4 ≤ z.im ^ 2) : t ≤ Real.sqrt 3 := by
  have hx {x : ℂ} (hm : x ∈ disk) (he : x.im = z.im) : |x.re| ≤ Real.sqrt 3/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt 3/2)).mp
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (mem_iff.mp hm) 2
    rw [norm_sq,he] at h1
    rw [sq_abs]
    linarith only [h1,hz,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have he := (abs_le.mp (hx h.2 (by simp))).2
  rw [add_re,ofReal_re] at he
  linarith only [he,(abs_le.mp (hx h.1 rfl)).1]

/-- Exact left and right endpoints of the five nonzero rows. The two
remaining levels are the antipodes numbered nine and three. -/
theorem endpoints :
    vertex 8 + 1 = vertex 10 ∧
    vertex 7 + ((Real.sqrt 3:ℝ):ℂ) = vertex 11 ∧
    vertex 6 + 2 = vertex 0 ∧
    vertex 5 + ((Real.sqrt 3:ℝ):ℂ) = vertex 1 ∧
    vertex 4 + 1 = vertex 2 := by
  repeat' first | constructor | apply Complex.ext
  all_goals norm_num [vertex,step,top,bottom]
  all_goals ring

theorem seven_rows :
    Row disk (vertex 9) 0 ∧ Units disk (vertex 8) (vertex 4) ∧
    Pair disk (vertex 7) (vertex 5) (Real.sqrt 3) ∧
    Row disk (vertex 6) 2 ∧ Row disk (vertex 3) 0 := by
  have h (i : Fin 12) := inscribed (vertex_mem i)
  obtain ⟨h8,h7,h6,h5,h4⟩ := endpoints
  have h1 : Seg disk 1 (vertex 8) := ⟨h _,h8.symm ▸ h _⟩
  have h2 : Seg disk 1 (vertex 4) := ⟨h _,h4.symm ▸ h _⟩
  refine ⟨Row.point (h _),⟨Row.one.mpr h1,Row.one.mpr h2,?_⟩,
    ⟨body,?_,⟨h _,h7.symm ▸ h _⟩,⟨h _,h5.symm ▸ h _⟩,?_,?_⟩,
    Row.two.mpr ⟨h _,h6.symm ▸ h _⟩,Row.point (h _)⟩
  · intro z hz
    have h3 := body.det_le_F h2 (Row.one.mp hz)
    have h4' := body.det_le_F (Row.one.mp hz) h1
    rw [F_eq (norm_one : ‖(1:ℂ)‖ = 1)] at h3 h4'
    simp [vertex,top,bottom,det] at h3 h4' ⊢
    constructor <;> linarith
  · exact (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num)
  · norm_num [vertex]
  · intro r s t hr hs he
    rcases le_total (1/2) s.im with hy | hy
    · exact narrow hs (by nlinarith)
    · exact narrow hr (by nlinarith)

theorem comparison_polygon :
    (3 + detRatio disk ^ 2) * maxDet disk / 2 = area dodecagon :=
  comparison_value.trans dodecagon_area.symm

end
end Pessimal.Comparison.Disk
