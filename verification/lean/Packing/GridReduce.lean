module

public import Packing.Admissible

@[expose] public section

/- A planar lattice reduction argument. Among generating pairs with a
fixed determinant, minimize the sum of their squared lengths. The resulting
product of lengths is at most twice the absolute determinant. -/
namespace Pessimal.Grid
noncomputable section
open Set Filter Topology Metric

variable {K : Set ℂ} {a b w : ℂ}

abbrev Index := ℤ × ℤ

private theorem least_energy (hd : det a b ≠ 0) :
    ∃ u v : Index, det (periodVec a b u) (periodVec a b v) = det a b ∧
      ∀ x y : Index, det (periodVec a b x) (periodVec a b y) = det a b →
        ‖periodVec a b u‖^2 + ‖periodVec a b v‖^2 ≤
        ‖periodVec a b x‖^2 + ‖periodVec a b y‖^2 := by
  let E := ‖a‖^2 + ‖b‖^2
  let f := fun t : Index × Index => ‖periodVec a b t.1‖^2 + ‖periodVec a b t.2‖^2
  let T := {t : Index × Index |
    det (periodVec a b t.1) (periodVec a b t.2) = det a b ∧ f t ≤ E}
  have ht : ((1,0),(0,1)) ∈ T := by simp [T,E,f,periodVec]
  have hf : T.Finite := by
    have h := finite_periods hd 0 (E+1)
    apply (h.prod h).subset
    rintro ⟨x,y⟩ ⟨_,he⟩
    change ‖periodVec a b x‖^2+‖periodVec a b y‖^2 ≤ E at he
    change periodVec a b x ∈ closedBall 0 _ ∧ periodVec a b y ∈ closedBall 0 _
    simp only [mem_closedBall,dist_zero_right]
    constructor <;> linarith only [he,sq_nonneg ‖periodVec a b x‖,sq_nonneg ‖periodVec a b y‖,
      sq_nonneg (‖periodVec a b x‖-1),sq_nonneg (‖periodVec a b y‖-1)]
  obtain ⟨⟨u,v⟩,hu,hmin⟩ := hf.isCompact.exists_isMinOn ⟨_,ht⟩
    (continuous_of_discreteTopology (f := f)).continuousOn
  refine ⟨u,v,hu.1,?_⟩
  intro x y hd'
  rcases le_total (f (x,y)) E with h|h
  · exact isMinOn_iff.mp hmin (x,y) ⟨hd',h⟩
  · exact hu.2.trans h

private theorem product_bound {x y : ℂ} (h1 : ‖x‖^2 ≤ ‖x+y‖^2)
    (h2 : ‖x‖^2 ≤ ‖x-y‖^2) (h3 : ‖y‖^2 ≤ ‖x+y‖^2)
    (h4 : ‖y‖^2 ≤ ‖y-x‖^2) : ‖x‖*‖y‖ ≤ 2*|det x y| := by
  let d := x.re*y.re+x.im*y.im
  have he : (‖x‖*‖y‖)^2 = d^2 + (det x y)^2 := by
    simp only [mul_pow,Complex.sq_norm,Complex.normSq_apply,d,det]
    ring
  have hd : 2*|d| ≤ ‖x‖^2 ∧ 2*|d| ≤ ‖y‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] at h1 h2 h3 h4 ⊢
    rw [show 2*|d| = |2*d| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],abs_le,abs_le]
    unfold d
    constructor <;> constructor <;> linarith only [h1,h2,h3,h4]
  have hp := mul_le_mul hd.1 hd.2 (by positivity) (by positivity)
  rw [← sq, mul_pow, sq_abs, ← mul_pow ‖x‖ ‖y‖] at hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow 2 |det x y|,sq_abs]
  linarith only [he,hp,sq_nonneg (det x y)]

theorem Good.reduce (h : Good K a b w) :
    ∃ x y, Good K x y w ∧ det x y = det a b ∧ ‖x‖*‖y‖ ≤ 2*|det a b| := by
  obtain ⟨u,v,he,hm⟩ := least_energy h.rank
  let x := periodVec a b u
  let y := periodVec a b v
  have he' : det x y = det a b := he
  have h1 : ‖x+y‖^2 + ‖y‖^2 ≥ ‖x‖^2 + ‖y‖^2 := by
    rw [show x+y = periodVec a b (u+v) from (periodVec_add ..).symm]
    apply hm
    rw [periodVec_add,← he]
    simp [det]; ring
  have h2 : ‖x-y‖^2 + ‖y‖^2 ≥ ‖x‖^2 + ‖y‖^2 := by
    rw [show x-y = periodVec a b (u-v) from (periodVec_sub ..).symm]
    apply hm
    rw [periodVec_sub,← he]
    simp [det]; ring
  have h3 : ‖x‖^2 + ‖x+y‖^2 ≥ ‖x‖^2 + ‖y‖^2 := by
    rw [show x+y = periodVec a b (u+v) from (periodVec_add ..).symm]
    apply hm
    rw [periodVec_add,← he]
    simp [det]; ring
  have h4 : ‖x‖^2 + ‖y-x‖^2 ≥ ‖x‖^2 + ‖y‖^2 := by
    rw [show y-x = periodVec a b (v-u) from (periodVec_sub ..).symm]
    apply hm
    rw [periodVec_sub,← he]
    simp [det]; ring
  refine ⟨x,y,?_,he,?_⟩
  · simpa using h.change u v 0 (he.symm ▸ h.rank)
  · rw [← he']
    exact product_bound (by linarith only [h1]) (by linarith only [h2])
      (by linarith only [h3]) (by linarith only [h4])

end
end Pessimal.Grid
