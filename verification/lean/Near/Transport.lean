module

public import Near.Selection
public import Universal.Inscribed

@[expose] public section

/- Coordinates determined by the vertices with indices zero, two and five. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric

namespace Base

variable {m u : Fin 7 → ℂ} {K H : Set ℂ} {ρ : ℝ} {e : ℂ ≃L[ℝ] ℂ}

def first (u : Fin 7 → ℂ) := u 2 - u 0
def second (u : Fin 7 → ℂ) := u 5 - u 0
def orient (u : Fin 7 → ℂ) := det (first u) (second u)

def adjust (m u : Fin 7 → ℂ) (x : ℂ) : ℂ :=
  m 0 + (det (x-u 0) (second u) / orient u) • first m +
    (det (first u) (x-u 0) / orient u) • second m

theorem adjust_self (hm : orient m ≠ 0) (x : ℂ) : adjust m m x = x :=
  frame_decompose hm (m 0) x

@[simp] theorem adjust_zero (m u : Fin 7 → ℂ) : adjust m u (u 0) = m 0 := by
  simp [adjust,det]

theorem adjust_two (hu : orient u ≠ 0) (m : Fin 7 → ℂ) : adjust m u (u 2) = m 2 := by
  have hd : det (first u) (first u) = 0 := by unfold det; ring
  change m 0 + (orient u / orient u) • first m + (det (first u) (first u) / orient u) • second m = _
  rw [div_self hu,one_smul,hd,zero_div,zero_smul,add_zero,first,add_sub_cancel]

theorem adjust_five (hu : orient u ≠ 0) (m : Fin 7 → ℂ) : adjust m u (u 5) = m 5 := by
  have hd : det (second u) (second u) = 0 := by unfold det; ring
  change m 0 + (det (second u) (second u) / orient u) • first m +
    (orient u / orient u) • second m = _
  rw [div_self hu,one_smul,hd,zero_div,zero_smul,add_zero,second,add_sub_cancel]

theorem orient_tendsto {α : Type*} {l : Filter α} {U : α → Fin 7 → ℂ}
    (hU : Tendsto U l (𝓝 m)) :
    Tendsto (fun n => orient (U n)) l (𝓝 (orient m)) :=
  tendsto_det ((hU.apply_nhds 2).sub (hU.apply_nhds 0))
    ((hU.apply_nhds 5).sub (hU.apply_nhds 0))

theorem adjust_tendsto {α : Type*} {l : Filter α} {U : α → Fin 7 → ℂ} {X : α → ℂ} {x : ℂ}
    (hm : orient m ≠ 0) (hU : Tendsto U l (𝓝 m)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun n => adjust m (U n) (X n)) l (𝓝 x) := by
  have h₁ := (hU.apply_nhds 2).sub (hU.apply_nhds 0)
  have h₂ := (hU.apply_nhds 5).sub (hU.apply_nhds 0)
  have h₃ := hX.sub (hU.apply_nhds 0)
  have hc : Tendsto (fun n => adjust m (U n) (X n)) l (𝓝 (adjust m m x)) :=
    (tendsto_const_nhds.add (((tendsto_det h₃ h₂).div (orient_tendsto hU) hm).smul
      tendsto_const_nhds)).add (((tendsto_det h₁ h₃).div (orient_tendsto hU) hm).smul
      tendsto_const_nhds)
  rwa [adjust_self hm] at hc

theorem adjust_affine (hm : 0 < orient m) (hu : 0 < orient u) :
    ∃ (e : ℂ ≃L[ℝ] ℂ) (t : ℂ), 0 < det (e 1) (e Complex.I) ∧
      adjust m u = fun x => t + e x := by
  unfold orient at hm hu
  let e := (frame (first u) (second u) hu.ne').symm.trans
    (frame (first m) (second m) hm.ne')
  refine ⟨e,m 0-e (u 0),?_,?_⟩
  · unfold e
    rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,
      det_frame,det_frame_symm]
    apply mul_pos hm
    exact div_pos (by simp [det]) hu
  · funext x
    have he : adjust m u x = m 0 + e (x-u 0) := by
      unfold adjust e
      rw [ContinuousLinearEquiv.trans_apply,frame_apply,frame_symm_re,frame_symm_im,← add_assoc]
      rfl
    rw [he,map_sub]
    abel

theorem shift_nonaffine (hne : ¬ AffineCopy H K) (e : ℂ ≃L[ℝ] ℂ) (t : ℂ) :
    ¬ AffineCopy H ((fun x => t + e x) '' K) := by
  let a : ℂ ≃ᵃ[ℝ] ℂ :=
    e.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℂ t)
  have he : (fun x => t + e x) = a := rfl
  rw [he]
  rintro ⟨b,hb⟩
  apply hne
  refine ⟨b.trans a.symm,?_⟩
  have hf : (⇑(b.trans a.symm)) = a.symm ∘ b := rfl
  rw [hf, image_comp, hb, image_image]
  simp

theorem shift_small (hK : Body K) (h : area K ≤ 2*ρ*delta K)
    (e : ℂ ≃L[ℝ] ℂ) (t : ℂ) :
    area ((fun x => t+e x) '' K) ≤ 2*ρ*delta ((fun x => t+e x) '' K) := by
  have he : (fun x => t+e x) '' K = (fun x => t+x) '' (e '' K) := by rw [image_image]
  have ha : area (e '' K) = |det (e 1) (e Complex.I)| * area K :=
    area_linear_image e.toLinearEquiv K
  rw [he,area_shift_image,(hK.frame_image e).delta_translate,
    ha,hK.delta_linear_image,mul_left_comm (2*ρ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem shift_supports (h : Supports K u) (he : 0 < det (e 1) (e Complex.I)) (t : ℂ) :
    Supports ((fun x => t+e x) '' K) (fun i => t+e (u i)) := by
  refine ⟨fun i => mem_image_of_mem _ (h.point i),?_⟩
  intro i z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hd (y : ℂ) : det (t+e y) (oppositeChord (fun i => t+e (u i)) i) =
      det t (e (oppositeChord u i)) + det (e 1) (e Complex.I) * det y (oppositeChord u i) := by
    rw [← det_linear_image e y]
    unfold oppositeChord
    rw [add_sub_add_left_eq_sub, ← map_sub]
    simp only [det,Complex.add_re,Complex.add_im]
    ring
  rw [hd,hd]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.support i x hx) he.le) _

end Base
end
end Pessimal.Near
