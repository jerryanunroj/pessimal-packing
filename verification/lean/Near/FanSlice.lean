module

public import Near.FanHull
import Mathlib.Tactic.FinCases

@[expose] public section

/- Disjoint sectors and a subdivision by five ordered interior rays. -/
namespace Pessimal.Near.Fan
noncomputable section
open Set

variable {M : Shape} {K : Set ℂ} {a b : ℝ} {g : Heights}

def InSector (M : Shape) (i : Fin 7) (z : ℂ) : Prop :=
  0 < det (M i) z ∧ 0 < det z (M (i+1))

private theorem advance {x y u z : ℂ} (hu : 0 < det x y)
    (hx : 0 < det u x) (hy : 0 < det u y)
    (hl : 0 < det x z) (hr : 0 < det z y) : 0 < det u z := by
  have he : det u z * det x y = det u x * det z y + det u y * det x z := by
    unfold det; ring
  exact pos_of_mul_pos_left (he.symm ▸ add_pos (mul_pos hx hr) (mul_pos hy hl)) hu.le

private theorem forward (ho : Ordered M) {i j : Fin 7} {z : ℂ}
    (hf : j = i+1 ∨ j = i+2 ∨ j = i+3) (hz : InSector M j z) :
    0 < det (M (i+1)) z := by
  rcases hf with rfl|rfl|rfl
  · exact hz.1
  · refine advance (ho (i+2)).1 ?_ ?_ hz.1 hz.2
    · rw [show i+2 = i+1+1 by rw [add_assoc]; rfl]
      exact (ho (i+1)).1
    · rw [show i+2+1 = i+1+2 by rw [add_assoc,add_assoc]; rfl]
      exact (ho (i+1)).2.1
  · refine advance (ho (i+3)).1 ?_ ?_ hz.1 hz.2
    · rw [show i+3 = i+1+2 by rw [add_assoc]; rfl]
      exact (ho (i+1)).2.1
    · rw [show i+3+1 = i+1+3 by rw [add_assoc,add_assoc]; rfl]
      exact (ho (i+1)).2.2

theorem sector_unique (ho : Ordered M) {i j : Fin 7} {z : ℂ}
    (hi : InSector M i z) (hj : InSector M j z) : i = j := by
  by_contra hne
  have cases : ∀ i j : Fin 7, i ≠ j →
      (j = i+1 ∨ j = i+2 ∨ j = i+3) ∨ (i = j+1 ∨ i = j+2 ∨ i = j+3) := by decide
  have impossible {x y : ℂ} (h : 0 < det x y) (h' : 0 < det y x) : False := by
    unfold det at h h'; linarith
  rcases cases i j hne with h|h
  · exact impossible hi.2 (forward ho h hj)
  · exact impossible hj.2 (forward ho h hi)

def coord (a b : ℝ) (k : Fin 7) : ℝ :=
  match k with
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => 1/2
  | 4 => 1-b
  | 5 => 1-a
  | 6 => 1

def lift (g : Heights) (i k : Fin 7) : ℝ :=
  match k with
  | 0 => 0
  | 1 => g i 0
  | 2 => g i 1
  | 3 => g i 2
  | 4 => g i 3
  | 5 => g i 4
  | 6 => 0

def vertex (M : Shape) (g : Heights) (a b : ℝ) (i k : Fin 7) : ℂ :=
  (1 + lift g i k) • ray M i (coord a b k)

def tile (M : Shape) (g : Heights) (a b : ℝ) (i : Fin 7) (k : Fin 6) : Set ℂ :=
  tri 0 (vertex M g a b i k.castSucc) (vertex M g a b i k.succ)

theorem ordered (h : Traced K M a b g) : StrictMono (coord a b) := by
  obtain ⟨ha,hb,hb'⟩ := h.knots
  rw [Fin.strictMono_iff_lt_succ]
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hb'
  · change (1:ℝ)/2 < 1-b; linarith
  · change 1-b < 1-a; linarith
  · change 1-a < 1; linarith

theorem lift_nonneg (h : Traced K M a b g) (i k : Fin 7) : 0 ≤ lift g i k := by
  fin_cases k
  · exact le_rfl
  · exact h.nonneg i 0
  · exact h.nonneg i 1
  · exact h.nonneg i 2
  · exact h.nonneg i 3
  · exact h.nonneg i 4
  · exact le_rfl

theorem vertex_zero (M : Shape) (g : Heights) (a b : ℝ) (i : Fin 7) :
    vertex M g a b i 0 = M i := by
  change ((1:ℝ)+0) • ray M i 0 = _
  simp [ray,mix]

theorem vertex_end (M : Shape) (g : Heights) (a b : ℝ) (i : Fin 7) :
    vertex M g a b i 6 = M (i+1) := by
  change ((1:ℝ)+0) • ray M i 1 = _
  simp [ray,mix]

theorem vertex_mem (h : Traced K M a b g) (i k : Fin 7) : vertex M g a b i k ∈ K := by
  have hm (j : Fin 5) := h.body.compact.isClosed.frontier_subset (h.hit i j)
  fin_cases k
  · rw [show (⟨0,by decide⟩:Fin 7) = 0 from rfl,vertex_zero]; exact h.points i
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3
  · exact hm 4
  · rw [show (⟨6,by decide⟩:Fin 7) = 6 from rfl,vertex_end]; exact h.points _

theorem tile_subset (h : Traced K M a b g) (i : Fin 7) (k : Fin 6) :
    tile M g a b i k ⊆ K := by
  have hm : range M ⊆ K := by rintro _ ⟨j,rfl⟩; exact h.points j
  exact tri_subset h.body.convex (convexHull_min hm h.body.convex (interior_subset h.order.center))
    (vertex_mem h i _) (vertex_mem h i _)


theorem vertex_det (M : Shape) (g : Heights) (a b : ℝ) (i k l : Fin 7) :
    det (vertex M g a b i k) (vertex M g a b i l) =
      (1+lift g i k)*(1+lift g i l)*(coord a b l-coord a b k)*base M i := by
  simp only [vertex,ray,mix,base,det,Complex.smul_re,Complex.smul_im,Complex.add_re,
    Complex.add_im,smul_eq_mul]
  ring

theorem vertex_pos (h : Traced K M a b g) (i : Fin 7) {k l : Fin 7} (hk : k < l) :
    0 < det (vertex M g a b i k) (vertex M g a b i l) := by
  rw [vertex_det]
  exact mul_pos (mul_pos (mul_pos (add_pos_of_pos_of_nonneg one_pos (lift_nonneg h i _))
    (add_pos_of_pos_of_nonneg one_pos (lift_nonneg h i _))) (sub_pos.mpr (ordered h hk)))
    (h.order i).1

theorem vertex_nonneg (h : Traced K M a b g) (i : Fin 7) {k l : Fin 7} (hk : k ≤ l) :
    0 ≤ det (vertex M g a b i k) (vertex M g a b i l) := by
  rcases hk.eq_or_lt with rfl|hlt
  · unfold det; exact le_of_eq (by ring)
  · exact (vertex_pos h i hlt).le

private theorem tri_left {u v w z : ℂ} (hz : z ∈ tri 0 v w) (hv : 0 ≤ det u v)
    (hw : 0 < det u w) : 0 < det u z := by
  obtain ⟨x,y,hx,hy,_,rfl⟩ := hz
  have he : det u (0 + x • (v-0) + y • (w-0)) = x * det u v + y * det u w := by
    simp only [det,sub_zero,zero_add,Complex.smul_re,Complex.smul_im,Complex.add_re,
      Complex.add_im,smul_eq_mul]; ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le hv) (mul_pos hy hw)

private theorem tri_right {u v w z : ℂ} (hz : z ∈ tri 0 v w) (hv : 0 < det v u)
    (hw : 0 ≤ det w u) : 0 < det z u := by
  obtain ⟨x,y,hx,hy,_,rfl⟩ := hz
  have he : det (0 + x • (v-0) + y • (w-0)) u = x * det v u + y * det w u := by
    simp only [det,sub_zero,zero_add,Complex.smul_re,Complex.smul_im,Complex.add_re,
      Complex.add_im,smul_eq_mul]; ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos hx hv) (mul_nonneg hy.le hw)

theorem tile_left (h : Traced K M a b g) {i : Fin 7} {k : Fin 6} {z : ℂ}
    (hz : z ∈ tile M g a b i k) {l : Fin 7} (hl : l ≤ k.castSucc) :
    0 < det (vertex M g a b i l) z :=
  tri_left hz (vertex_nonneg h i hl) (vertex_pos h i (hl.trans_lt Fin.castSucc_lt_succ))

theorem tile_right (h : Traced K M a b g) {i : Fin 7} {k : Fin 6} {z : ℂ}
    (hz : z ∈ tile M g a b i k) {l : Fin 7} (hl : k.succ ≤ l) :
    0 < det z (vertex M g a b i l) :=
  tri_right hz (vertex_pos h i (Fin.castSucc_lt_succ.trans_le hl)) (vertex_nonneg h i hl)

theorem tile_sector (h : Traced K M a b g) {i : Fin 7} {k : Fin 6} {z : ℂ}
    (hz : z ∈ tile M g a b i k) : InSector M i z := by
  have hl := tile_left h hz (Fin.zero_le _)
  have hr := tile_right h hz (show k.succ ≤ 6 from Fin.le_last _)
  rw [vertex_zero] at hl
  rw [vertex_end] at hr
  exact ⟨hl,hr⟩

private theorem tile_order (h : Traced K M a b g) {i : Fin 7} {k l : Fin 6} {z : ℂ}
    (hk : z ∈ tile M g a b i k) (hl : z ∈ tile M g a b i l) (hne : k < l) : False := by
  have h1 := tile_right h hk (Fin.succ_le_castSucc_iff.mpr hne)
  have h2 := tile_left h hl le_rfl
  unfold det at h1 h2
  linarith

theorem tile_disjoint (h : Traced K M a b g) :
    Pairwise (Function.onFun Disjoint
      (fun p : Fin 7 × Fin 6 => tile M g a b p.1 p.2)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ hne
  apply disjoint_left.mpr
  intro z hi hj
  obtain rfl : i = j := sector_unique h.order (tile_sector h hi) (tile_sector h hj)
  rcases lt_or_gt_of_ne (show k ≠ l from fun he => hne (Prod.ext rfl he)) with hkl|hlk
  · exact tile_order h hi hj hkl
  · exact tile_order h hj hi hlk

end
end Pessimal.Near.Fan

