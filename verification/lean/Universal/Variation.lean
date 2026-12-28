module

public import Universal.Strip
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Quadratic one-sided estimate for the covariogram.
Thin parallelograms compare neighboring caps without differentiating
boundary parametrizations or assuming smoothness. -/
namespace Pessimal
noncomputable section
open Set Filter Topology MeasureTheory

variable {K : Set ℂ} {p q z w x c B : ℂ}

namespace Strip

def box (c z B : ℂ) (a b u v : ℝ) : Set ℂ :=
  {x | ∃ t ∈ Ico a b, ∃ s ∈ Ico u v, x = c + t • z + s • B}

theorem box_area (hd : 0 < det z B) (c : ℂ) {a b u v : ℝ} (hab : a < b) (huv : u < v) :
    area (box c z B a b u v) = (b-a)*(v-u)*det z B := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr huv
  have he : box c z B a b u v = (fun y => c+a • z+u • B+y) ''
      cell ((b-a) • z) ((v-u) • B) := by
    ext x
    constructor
    · rintro ⟨t, ⟨ht₁, ht₂⟩, s, ⟨hs₁, hs₂⟩, rfl⟩
      refine ⟨(t-a) • z+(s-u) • B, ?_, ?_⟩
      · refine ⟨(t-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ht₁) h₁.le, ?_⟩,
          (s-u)/(v-u), ⟨div_nonneg (sub_nonneg.mpr hs₁) h₂.le, ?_⟩, ?_⟩
        · rw [div_lt_iff₀ h₁, one_mul]
          exact sub_lt_sub_right ht₂ _
        · rw [div_lt_iff₀ h₂, one_mul]
          exact sub_lt_sub_right hs₂ _
        · rw [smul_smul, smul_smul, div_mul_cancel₀ _ h₁.ne', div_mul_cancel₀ _ h₂.ne']
      · module
    · rintro ⟨_, ⟨t, ⟨ht₁,ht₂⟩,s,⟨hs₁,hs₂⟩,rfl⟩,rfl⟩
      refine ⟨a+t*(b-a), ⟨le_add_of_nonneg_right (mul_nonneg ht₁ h₁.le), ?_⟩,
        u+s*(v-u), ⟨le_add_of_nonneg_right (mul_nonneg hs₁ h₂.le), ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      · module
  rw [he, area_shift_image, cell_area]
  have hf : det ((b-a) • z) ((v-u) • B) = (b-a)*(v-u)*det z B := by
    simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hf, abs_of_pos (mul_pos (mul_pos h₁ h₂) hd)]

theorem box_finite (hd : 0 < det z B) (c : ℂ) {a b u v : ℝ} (hab : a < b) (huv : u < v) :
    volume (box c z B a b u v) ≠ ⊤ := by
  intro hinf
  have h := box_area hd c hab huv
  unfold area Measure.real at h
  rw [hinf, ENNReal.toReal_top] at h
  exact (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr huv)) hd).ne h

variable {r a : ℝ}

private theorem outside_box (hK : Body K) (hs : StrictConvex ℝ K)
    (hc : Seg (frontier K) B c) (hd : 0 < det z B) (hr : 0 < r)
    (he : c+r • z+(1/2:ℝ) • B ∈ K) (ha : a < 0) :
    cap K c B (a*det z B) \ cap K c B 0 ⊆ box c z B a 0 (a/r) (1-a/r) := by
  rintro x ⟨⟨hx,hx₁⟩,hx₂⟩
  have h₀ : det (x-c) B < 0 := lt_of_not_ge (fun ht => hx₂ ⟨hx, ht⟩)
  let t := det (x-c) B / det z B
  let s := det z (x-c) / det z B
  have hf : c+t • z+s • B = x := frame_decompose hd.ne' c x
  have ht₁ : a ≤ t := (le_div_iff₀ hd).mpr hx₁
  have ht₂ : t < 0 := div_neg_of_neg_of_pos h₀ hd
  have hB : B ≠ 0 := by intro h; simp [h,det] at hd
  have hb := hK.section_cone hs hc hB hr ht₂.le he (show c+t • z+s • B ∈ K from hf.symm ▸ hx)
  refine ⟨t, ⟨ht₁,ht₂⟩, s, ⟨?_,?_⟩, hf.symm⟩
  · rw [div_le_iff₀ hr]
    linarith
  · rw [lt_sub_comm, div_lt_iff₀ hr]
    linarith

private theorem inside_box (hK : Body K) (hc : Seg (frontier K) B c)
    (hd : 0 < det z B) (hr : 0 < r) (he : c+r • z+(1/2:ℝ) • B ∈ K)
    (ha : 0 < a) (ha' : 2*a < r) :
    box c z B 0 a (a/r) (1-a/r) ⊆ cap K c B 0 \ cap K c B (a*det z B) := by
  rintro _ ⟨t, ⟨ht₁, ht₂⟩, s, ⟨hs₁, hs₂⟩, rfl⟩
  have hf : det (c+t • z+s • B - c) B = t*det z B := by
    simp only [det, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  refine ⟨⟨?_, hf.symm ▸ mul_nonneg ht₁ hd.le⟩, ?_⟩
  · have hrt : 0 < r-t := by linarith
    rw [div_le_iff₀ hr] at hs₁
    rw [lt_sub_comm, div_lt_iff₀ hr] at hs₂
    let f := (r*s-t/2)/(r-t)
    have hmem : f ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (by linarith) hrt.le, (div_le_iff₀ hrt).mpr (by linarith)⟩
    have hm := hK.segment_mem (hK.mem_of_frontier hc.1) (hK.mem_of_frontier hc.2) hmem
    have hwt : (r-t)/r+t/r=1 := by rw [← add_div, sub_add_cancel, div_self hr.ne']
    convert hK.convex hm he (div_nonneg hrt.le hr.le) (div_nonneg ht₁ hr.le) hwt using 1
    apply smul_right_injective ℂ hr.ne'
    unfold f
    simp only [smul_add, smul_smul]
    field_simp
    module
  · rintro ⟨_, h⟩
    rw [hf] at h
    exact (mul_lt_mul_of_pos_right ht₂ hd).not_ge h

private theorem cap_step (hK : Body K) (hs : StrictConvex ℝ K)
    (hc : Seg (frontier K) B c) (hd : 0 < det z B) (hr : 0 < r)
    (he : c+r • z+(1/2:ℝ) • B ∈ K) (a : ℝ) :
    area (cap K c B (a*det z B)) - area (cap K c B 0) ≤
      (2*(a/r)-1)*a*det z B := by
  have hc₀ := cap_compact hK c B 0
  have hc₁ := cap_compact hK c B (a*det z B)
  rcases lt_or_ge a 0 with ha | ha
  · have hsub : cap K c B 0 ⊆ cap K c B (a*det z B) := fun _ hx =>
      ⟨hx.1, (mul_nonpos_of_nonpos_of_nonneg ha.le hd.le).trans hx.2⟩
    have hgap : a/r < 1-a/r := by linarith [div_neg_of_neg_of_pos ha hr]
    have hm : area (cap K c B (a*det z B) \ cap K c B 0) ≤
        area (box c z B a 0 (a/r) (1-a/r)) :=
      measureReal_mono (outside_box hK hs hc hd hr he ha) (box_finite hd c ha hgap)
    have heq : area (cap K c B (a*det z B) \ cap K c B 0) =
        area (cap K c B (a*det z B)) - area (cap K c B 0) :=
      measureReal_sdiff hsub hc₀.isClosed.measurableSet hc₁.measure_ne_top
    rw [heq, box_area hd c ha hgap] at hm
    linarith
  · have hsub : cap K c B (a*det z B) ⊆ cap K c B 0 := fun _ hx =>
      ⟨hx.1, (mul_nonneg ha hd.le).trans hx.2⟩
    rcases lt_or_ge (2*a) r with ha' | ha'
    · rcases eq_or_lt_of_le ha with hh | hh
      · simp [← hh]
      have hgap : a/r < 1-a/r := by
        have : a/r < 1/2 := (div_lt_iff₀ hr).mpr (by linarith)
        linarith
      have hm : area (box c z B 0 a (a/r) (1-a/r)) ≤
          area (cap K c B 0 \ cap K c B (a*det z B)) :=
        measureReal_mono (inside_box hK hc hd hr he hh ha')
          (measure_ne_top_of_subset sdiff_subset hc₀.measure_ne_top)
      have heq : area (cap K c B 0 \ cap K c B (a*det z B)) =
          area (cap K c B 0) - area (cap K c B (a*det z B)) :=
        measureReal_sdiff hsub hc₁.isClosed.measurableSet hc₀.measure_ne_top
      rw [heq, box_area hd c hh hgap] at hm
      linarith
    · have hm : area (cap K c B (a*det z B)) ≤ area (cap K c B 0) :=
        measureReal_mono hsub hc₀.measure_ne_top
      have hh : 0 ≤ 2*(a/r)-1 := by
        have : 1/2 ≤ a/r := (le_div_iff₀ hr).mpr (by linarith)
        linarith
      exact (sub_nonpos.mpr hm).trans (mul_nonneg (mul_nonneg hh ha) hd.le)

theorem cap_estimate (hK : Body K) (hs : StrictConvex ℝ K)
    (hc : Seg (frontier K) B c) (hd : 0 < det z B) (hr : 0 < r)
    (he : c+r • z+(1/2:ℝ) • B ∈ K) (t : ℝ) :
    area (cap K c B t) - area (cap K c B 0) ≤ -t + (2/(r*det z B))*t^2 := by
  have hh := cap_step hK hs hc hd hr he (t/det z B)
  rw [div_mul_cancel₀ _ hd.ne', mul_assoc, div_mul_cancel₀ _ hd.ne'] at hh
  apply hh.trans_eq
  field_simp
  ring

end Strip

theorem ChordPair.cov_estimate (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) {r : ℝ} (hr : 0 < r)
    (he : q+z+r • z+(1/2:ℝ) • (p-q) ∈ K) (w : ℂ) :
    covArea K w - covArea K z ≤
      det (p-q) (w-z) + (2/(r*det z (p-q))) * (det (p-q) (w-z))^2 := by
  have hc : Seg (frontier K) (p-q) (q+z) := by
    refine ⟨(h.bot_frontier hK).2, ?_⟩
    rw [show q+z+(p-q) = p+z by abel]
    exact (h.top_frontier hK).2
  have hm := Strip.covArea_le hK z w q (p-q)
  have hu := Strip.cap_estimate hK hs hc h.pos hr he (det (w-z) (p-q))
  have hd : det (w-z) (p-q) = -det (p-q) (w-z) := by unfold det; ring
  rw [hd, neg_neg, neg_sq] at hu
  rw [hd] at hm
  rw [Strip.covArea_exact hK hs h]
  linarith

end
end Pessimal
