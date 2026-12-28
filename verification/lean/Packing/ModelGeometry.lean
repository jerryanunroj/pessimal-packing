module

public import Packing.Markers
public import Packing.LocalResult

@[expose] public section

/- The disk radii, sides, endpoints and four-reflection description of
the displayed packing, in the article's orientation. -/
namespace Pessimal
noncomputable section
open Set Metric

theorem reflected_shift (K : Set ℂ) (a b w : ℂ) (n : ℤ × ℤ) :
    range (doubleCopy K a b (w+periodVec a b n)) = range (doubleCopy K a b w) := by
  have he (m : ℤ × ℤ) : doubleCopy K a b (w+periodVec a b n) (true,m) =
      doubleCopy K a b w (true,m+n) := by
    simp only [doubleCopy,turn,translate,ite_true,image_image,periodVec_add]
    congr 1
    funext z
    abel
  ext T
  constructor
  · rintro ⟨⟨r,m⟩,rfl⟩
    cases r
    · exact ⟨(false,m),rfl⟩
    · exact ⟨(true,m+n),(he m).symm⟩
  · rintro ⟨⟨r,m⟩,rfl⟩
    cases r
    · exact ⟨(false,m),rfl⟩
    · exact ⟨(true,m-n),by rw [he,sub_add_cancel]⟩

namespace Seven
open Heptagon Real
open scoped ComplexConjugate

theorem H_disk : H ⊆ closedBall (0:ℂ) 1 := copy_disk _ _

theorem H_inball : closedBall (0:ℂ) u ⊆ H := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  apply mem_H.mpr
  intro j
  let θ := t-(j:ℝ)*(2*t)
  have he : (z.re*cos θ+z.im*sin θ)^2 + (z.im*cos θ-z.re*sin θ)^2 = ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    have hi := congrArg (fun x : ℝ => (z.re^2+z.im^2)*x) (sin_sq_add_cos_sq θ)
    linarith only [hi]
  exact (le_of_sq_le_sq (by linarith only [he,sq_nonneg (z.im*cos θ-z.re*sin θ)])
    (norm_nonneg z)).trans hz

theorem H_inradius {c : ℂ} {R : ℝ} (hb : closedBall c R ⊆ H) : R ≤ u := by
  by_contra! hr
  have hp : 0 < R := u_pos.trans hr
  have hn (j : ℤ) : c.re*cos (t-j*(2*t)) + c.im*sin (t-j*(2*t)) < 0 := by
    let θ := t-(j:ℝ)*(2*t)
    have hw : c+R • unit θ ∈ closedBall c R := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,
        unit_norm,mul_one]
    have hi := mem_H.mp (hb hw) j
    change c.re*cos θ+c.im*sin θ < 0
    change (c+R • unit θ).re*cos θ+(c+R • unit θ).im*sin θ ≤ u at hi
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,unit] at hi
    linarith only [hr,hi,congrArg (fun x : ℝ => R*x) (sin_sq_add_cos_sq θ)]
  have hc : c ≠ 0 := by
    intro hz
    have he := hn 0
    simp [hz] at he
  have ht : 0 < 2 / ‖c‖ := div_pos two_pos (norm_pos_iff.mpr hc)
  have hs : (2/‖c‖) • c ∈ H := by
    apply mem_H.mpr
    intro j
    rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc,← mul_add]
    exact (mul_neg_of_pos_of_neg ht (hn j)).le.trans u_pos.le
  have h := H_disk hs
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le,
    div_mul_cancel₀ _ (norm_pos_iff.mpr hc).ne'] at h
  norm_num at h

theorem H_side_length (i : Fin 7) : dist (Near.m i) (Near.m (i+1)) = 2*v := by
  rw [dist_eq_norm,Near.m_add,← mul_one (Near.m i),mul_assoc,one_mul,
    ← mul_sub,norm_mul,Near.m_norm,one_mul]
  have he : ‖1-Near.m 1‖^2 = (2*v)^2 := by
    rw [Near.m_one,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    have h : v^2+u^2 = 1 := sin_sq_add_cos_sq _
    linarith only [h,congrArg (fun x => u^2*x) h]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_pos two_pos v_pos).le).mp he

theorem H_side_contacts :
    offset/2 ∈ openSegment ℝ (Near.m 1) (Near.m 2) ∧
    (offset-horizontal)/2 ∈ openSegment ℝ (Near.m 2) (Near.m 3) := by
  obtain ⟨ha,hab,hb⟩ := Near.nominal_knots
  rw [show offset/2 = topRight by apply Complex.ext <;> simp [offset,topRight],
    show (offset-horizontal)/2 = topLeft by apply Complex.ext <;> simp [offset,horizontal,topLeft],
    ← Near.ray_upper_right,← Near.ray_upper_left]
  exact ⟨⟨1-Near.a,Near.a,by linarith,ha,by ring,rfl⟩,
    ⟨1-Near.b,Near.b,by linarith,ha.trans hab,by ring,rfl⟩⟩

theorem horizontal_halfFrame : HalfFrame H half (-(u:ℂ)) topLeft (conj topLeft) := by
  refine ⟨H_body,half_direction,⟨H_left,?_⟩,top_chord,flip_chord top_chord,?_⟩
  · rw [show -(u:ℂ) + 2*half = 1 by unfold half d; push_cast; ring]
    exact H_right
  · rw [F_horizontal]
    simp [det,half_re,half_im,topLeft,critical]
    ring

theorem article_is_construction :
    range (doubleCopy H (2*half) (2*(topLeft-conj topLeft)) (2*conj topLeft)) =
      articlePacking := by
  have he : 2*half = horizontal := by
    apply Complex.ext <;> simp [half_re,half_im,horizontal]
    ring
  have hv : 2*(topLeft-conj topLeft) = vertical := by
    apply Complex.ext <;> simp [topLeft,vertical]
  have hw : 2*conj topLeft = offset+periodVec horizontal vertical (-1,-1) := by
    apply Complex.ext <;> simp [periodVec,offset,horizontal,vertical,topLeft] <;> ring
  rw [he,hv,hw,reflected_shift]
  rfl

end Seven
end
end Pessimal
