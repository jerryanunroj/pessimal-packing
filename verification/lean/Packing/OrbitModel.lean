module

public import Packing.Continuation

@[expose] public section

/- Continue a single tight base across the whole plane. Every point of the
plane lies too near one of the resulting centers to add any further copy. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set Metric

variable {A : PlanePacking} {x τ : ℂ}

private theorem integer_steps (P : ℂ → Prop) {v : ℂ}
    (hs : ∀ z, P z → P (z+v) ∧ P (z-v)) {z : ℂ} (hz : P z) (i : ℤ) :
    P (z + (i:ℝ) • v) := by
  induction i using Int.induction_on with
  | zero => simpa
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,add_smul,one_smul,← add_assoc]
    exact (hs _ ih).1
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one,sub_smul,one_smul,← add_sub_assoc]
    exact (hs _ ih).2

theorem Base.periods (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid) (n : ℤ × ℤ) :
    Base A (x + τ * periodVec horizontal vertical n) τ := by
  have ha := integer_steps (fun z => Base A z τ)
    (fun _ h => h.shift_horizontal hs hl) h n.1
  have hb := integer_steps (fun z => Base A z τ)
    (fun _ h => h.shift_vertical hs hl) ha n.2
  convert hb using 1
  simp only [periodVec,Complex.real_smul]
  ring

theorem center_mark (i : Bool × ℤ × ℤ) :
    latticeMark (center i) = if i.1 then t else 0 := by
  rcases i with ⟨_|_,n⟩
  · exact mark1 (center_odd _)
  · exact mark0 (center_even _)

theorem Base.model_sites (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid)
    (i : Bool × ℤ × ℤ) :
    Site A (x + τ * (center i).asC) (if i.1 then -(τ^7) else τ^7) := by
  rcases i with ⟨_|_,n⟩
  · have he := (h.periods hs hl n).apex hs hl true
    change Site A (x + τ * (periodVec horizontal vertical n + offset)) (τ^7)
    rw [mul_add,← add_assoc]
    exact he
  · simp only [center,asC_toPt,ite_true,add_zero]
    exact (h.periods hs hl n).left

private theorem rounded (x d : ℝ) (h : 0 < d) (hd : d < 2) :
    ∃ n : ℤ, |x - n*d| < 1 := by
  refine ⟨round (x/d),?_⟩
  have he := mul_le_mul_of_nonneg_right (abs_sub_round (x/d)) (abs_nonneg d)
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ h.ne',abs_of_pos h] at he
  linarith

theorem model_covers (z : ℂ) : ∃ i : Bool × ℤ × ℤ, ‖z-(center i).asC‖^2 ≤ 2 := by
  obtain ⟨j,hj⟩ := rounded z.im Y Y_pos Y_bounds.2
  have hd : d < 2 := by linarith [d_bounds.2]
  have hg {p : Pt} (hx : |z.re-p.x| < 1) (hy : |z.im-p.y| < 1) : ‖z-p.asC‖^2 ≤ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hx.le 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
    rw [sq_abs] at h1 h2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Pt.asC]
    linarith
  rcases Int.even_or_odd j with ⟨k,hk⟩|⟨k,hk⟩
  · obtain ⟨n,hn⟩ := rounded z.re d d_pos hd
    refine ⟨(true,n,k),hg ?_ ?_⟩
    · simpa [center,toPt,periodVec,horizontal,vertical] using hn
    · simp [center,toPt,periodVec,horizontal,vertical]
      rw [hk,Int.cast_add] at hj
      convert hj using 2
      ring
  · obtain ⟨n,hn⟩ := rounded (z.re-X) d d_pos hd
    refine ⟨(false,n,k),hg ?_ ?_⟩
    · simp [center,toPt,periodVec,horizontal,vertical,offset]
      convert hn using 2
      ring
    · simp [center,toPt,periodVec,horizontal,vertical,offset]
      rw [hk] at hj
      push_cast at hj
      convert hj using 2
      ring


theorem Base.exhaustive (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid)
    (p : Pt) (hp : p ∈ A.centers) :
    ∃ i : Bool × ℤ × ℤ, p = toPt (x + τ * (center i).asC) := by
  obtain ⟨i,hi⟩ := model_covers ((p.asC-x)/τ)
  refine ⟨i,?_⟩
  let q := toPt (x + τ * (center i).asC)
  have hq : q ∈ A.centers := (h.model_sites hs hl i).mem
  have hd : d2 q p ≤ 2 := by
    rw [d2_complex]
    have he : p.asC - q.asC = τ * ((p.asC-x)/τ - (center i).asC) := by
      rw [mul_sub,mul_div_cancel₀ _ (unit_ne h.norm)]
      unfold q
      rw [asC_toPt]
      ring
    rwa [he,norm_mul,h.norm,one_mul]
  by_contra hn
  have hpack : Packed A.mark {q,p} := by
    apply A.packed
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hq
    · rwa [Finset.mem_singleton.mp hz]
  exact hd.not_gt (hpack.spacing2 (by simp) (by simp) (Ne.symm hn))

end
end Pessimal.Seven

