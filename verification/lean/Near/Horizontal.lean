module

public import Packing.Horizontal

@[expose] public section

/- Uniqueness of the horizontal diameter and of its two maximizing
half-chords, used in passing to the limit in the local argument. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Real Set Metric
open scoped ComplexConjugate

theorem horizontal_full {l : ℝ} {k : ℂ} (hl : 1 ≤ l) (hk : Seg H ((2*l) • half) k) :
    l = 1 ∧ k = -(u:ℂ) := by
  have ha := (H_band hk.1).1
  have hb := (H_band hk.2).2
  rw [Complex.add_re,Complex.smul_re,smul_eq_mul,half_re] at hb
  have hd : d = 1+u := rfl
  obtain rfl : l = 1 := le_antisymm
    (le_of_mul_le_mul_right (by linarith : l*d ≤ 1*d) d_pos) hl
  have hr : k.re = -u := by linarith
  have hz := mem_closedBall.mp (copy_disk t origin hk.2)
  rw [show origin.asC = 0 from rfl,dist_zero_right] at hz
  have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,smul_eq_mul,half_re,half_im,hr,hd] at hs
  have hi : k.im = 0 := by nlinarith
  exact ⟨rfl,Complex.ext (by simp [hr]) (by simp [hi])⟩

theorem top_unique {p : ℂ} (hp : Seg H half p) (hi : Y/2 ≤ p.im) : p = topLeft := by
  have he := le_antisymm (chord_top hp) hi
  have h3 := mem_H.mp hp.2 (-1)
  have h5 := mem_H.mp hp.1 (-2)
  rw [show t-((-1:ℤ):ℝ)*(2*t) = 3*t by push_cast; ring,
    Complex.add_re,Complex.add_im,half_re,half_im,add_zero,he] at h3
  rw [show t-((-2:ℤ):ℝ)*(2*t) = 5*t by push_cast; ring,he] at h5
  have hp3 : 0 < cos (3*t) :=
    cos_pos_of_mem_Ioo ⟨by linarith [t_pos,Real.pi_pos],by linarith [t_seven,t_pos]⟩
  have hp5 : cos (5*t) < 0 := by rw [cos_5t]; linarith [u2_bounds.1]
  refine Complex.ext ?_ he
  change p.re = (X-d)/2
  exact le_antisymm (le_of_mul_le_mul_right (by linarith [contact_left]) hp3)
    (le_of_mul_le_mul_right (by linarith [contact_right]) (neg_pos.mpr hp5))

theorem horizontal_pair {p r : ℂ} (hp : Seg H half p) (hr : Seg H half r)
    (he : critical ≤ det half (p-r)) : p = topLeft ∧ r = conj topLeft := by
  have hp' := chord_top hp
  have hr' := chord_top (flip_chord hr)
  rw [critical,det,half_re,half_im,Complex.sub_im] at he
  have hd : Y ≤ p.im-r.im := le_of_mul_le_mul_left (by linarith : d*Y ≤ d*(p.im-r.im)) d_pos
  rw [Complex.conj_im] at hr'
  have h' := top_unique (flip_chord hr) (by rw [Complex.conj_im]; linarith)
  exact ⟨top_unique hp (by linarith),by rw [← h']; simp⟩

end
end Pessimal.Seven

