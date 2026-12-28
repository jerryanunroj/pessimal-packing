module

public import Tests.Projection
public import Universal.FanCover

@[expose] public section

/- Two points at equal height in a cap. The diagonal of their convex
hull with the base partitions it into two triangles up to null sets. -/
namespace Pessimal.Tests
noncomputable section
open Set Filter MeasureTheory Cert Cap

variable {a b c d x : ℂ} {K : Set ℂ} {t H : ℝ}

private theorem side_flip (a b x : ℂ) : side b a x = -side a b x := by
  simp only [side,det,Complex.sub_re,Complex.sub_im]
  ring

private theorem in_triangle (ha : 0 < side a b x) (hb : 0 < side b c x)
    (hc : 0 < side c a x) : x ∈ tri a b c := by
  have he : side a b x + side b c x + side c a x = side a b c := by
    simp only [side,det,Complex.sub_re,Complex.sub_im]
    ring
  have h : 0 < side a b c := by linarith only [ha,hb,hc,he]
  refine ⟨side c a x / side a b c,side a b x / side a b c,
    div_pos hc h,div_pos ha h,?_,?_⟩
  · rw [← add_div,div_lt_iff₀ h]
    linarith only [hb,he]
  · rw [side_cycle a x c]
    exact (frame_decompose (show det (b-a) (c-a) ≠ 0 from h.ne') a x).symm

private theorem strict_side {u v w : ℂ} {S : Set ℂ}
    (hn : 0 < side u v w) (hs : ∀ z ∈ S, 0 ≤ side u v z) :
    ∀ᵐ z : ℂ ∂volume, z ∈ convexHull ℝ S → 0 < side u v z := by
  filter_upwards [side_ae_ne hn.ne'] with z hz h
  exact lt_of_le_of_ne (convexHull_min (fun _ hx => hs _ hx) (side_convex _ _) h) hz.symm

/-- The diagonal a,d splits the hull into the open triangles with
opposite vertices b,c, up to measure zero. A top of length zero is allowed. -/
private theorem diagonal (h : 0 < side a c b) (ht : 0 ≤ t)
    (hp : d = c + t • (b-a)) :
    sector b a d c =ᵐ[volume] convexHull ℝ ({a,b,c,d} : Set ℂ) ∧
      2 * area (sector b a d c) = (1+t) * side a c b := by
  have h₁ : side a d b = side a c b := by
    rw [hp]
    simp only [side,det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have h₂ : side a c d = t * side a c b := by
    rw [hp]
    simp only [side,det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have h₃ : side c d b = t * side a c b := by
    rw [hp]
    simp only [side,det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hdb : 0 < side d b a := by rw [← side_cycle d b a,h₁]; exact h
  have hdb' : 0 ≤ side d b c := by rw [← side_cycle d b c,h₃]; exact mul_nonneg ht h.le
  have hba : 0 < side b a c := by rw [side_cycle a c b]; exact h
  have hba' : 0 < side b a d := by rw [side_cycle a d b,h₁]; exact h
  have hac : 0 ≤ side a c d := by rw [h₂]; exact mul_nonneg ht h.le
  have had : 0 < side a d b := h₁.trans_gt h
  have had' : side a d c ≤ 0 := by rw [side_neg]; exact neg_nonpos.mpr hac
  refine ⟨?_,?_⟩
  · let Q : Set ℂ := {a,b,c,d}
    have l₁ := strict_side (S := Q) h (by
      rintro _ (rfl|rfl|rfl|rfl) <;> simp [h.le,hac])
    have l₂ := strict_side (S := Q) hdb (by
      rintro _ (rfl|rfl|rfl|rfl) <;> simp [hdb.le,hdb'])
    have l₃ := strict_side (S := Q) hba (by
      rintro _ (rfl|rfl|rfl|rfl) <;> simp [hba.le,hba'.le])
    have l₄ : ∀ᵐ z : ℂ ∂volume, 0 < t → z ∈ convexHull ℝ Q → 0 < side c d z := by
      by_cases hpos : 0 < t
      · have hp₁ : 0 < side c d a := by rw [← side_cycle c d a,h₂]; exact mul_pos hpos h
        have hp₂ : 0 < side c d b := h₃.trans_gt (mul_pos hpos h)
        exact (strict_side (S := Q) hp₁ (by
          rintro _ (rfl|rfl|rfl|rfl) <;> simp [hp₁.le,hp₂.le])).mono
            (fun _ hx _ => hx)
      · exact Eventually.of_forall (fun _ ht' => (hpos ht').elim)
    filter_upwards [l₁,l₂,l₃,l₄,side_ae_ne had.ne'] with z ha hb hc hd hn
    constructor
    · have hh := subset_convexHull ℝ Q
      intro hz
      exact sector_subset (o := b) (a := a) (b := d) (z := c) (convex_convexHull ℝ Q)
        (hh (by simp [Q])) (hh (by simp [Q])) (hh (by simp [Q])) (hh (by simp [Q])) hz
    · intro hz
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have ht' : 0 < t := by
          by_contra! hm
          have e : d = c := by simpa [le_antisymm hm ht] using hp
          rw [e] at hneg
          exact (ha hz).asymm hneg
        have hda : 0 < side d a z := by rw [side_flip,neg_pos]; exact hneg
        obtain ⟨u,v,hu,hv,he,heq⟩ := in_triangle (hd ht' hz) hda (ha hz)
        exact Or.inr ⟨v,u,hv,hu,by rwa [add_comm],by rw [heq]; abel⟩
      · exact Or.inl (in_triangle (hc hz) hpos (hb hz))
  · rw [sector_area had had',side_neg,neg_neg,h₁]
    change side a c d + side a c b = _
    rw [h₂]
    ring

private theorem ordered_area (h : 0 < side a c b) (ht : 0 ≤ t)
    (hp : d-c = t • (b-a)) (hc : side a c b = dist b a * H) :
    area (convexHull ℝ ({a,b,c,d} : Set ℂ)) = (dist b a + dist d c) * H / 2 := by
  obtain ⟨he,hm⟩ := diagonal h ht (d := d) (by rw [← hp,add_sub_cancel])
  have hv : area (sector b a d c) = area (convexHull ℝ ({a,b,c,d} : Set ℂ)) :=
    measureReal_congr he
  have hr : dist d c = t * dist b a := by
    rw [dist_eq_norm,dist_eq_norm,hp,norm_smul,Real.norm_of_nonneg ht]
  rw [hv,hc] at hm
  rw [hr]
  linarith only [hm]

private theorem flat_area (hab : b ≠ a) (hc : side a b c = 0) (hd : side a b d = 0) :
    area (convexHull ℝ ({a,b,c,d} : Set ℂ)) = 0 := by
  have hs : side a b (a + Complex.I * (b-a)) ≠ 0 := by
    have he : side a b (a + Complex.I * (b-a)) = ‖b-a‖^2 := by
      rw [side,add_sub_cancel_left]
      simp [det,Complex.sq_norm,Complex.normSq_apply]
      ring
    rw [he]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  let Q : Set ℂ := {a,b,c,d}
  have hz (z : ℂ) (h : z ∈ Q) : side a b z = 0 := by
    rcases h with rfl|rfl|rfl|rfl <;> simp [hc,hd]
  have hh : convexHull ℝ Q ⊆ {z | ¬side a b z ≠ 0} := by
    intro z h
    apply not_not.mpr
    have hp : 0 ≤ side a b z :=
      convexHull_min (fun w hw => (hz w hw).ge) (side_convex a b) h
    have hm : 0 ≤ side b a z :=
      convexHull_min (fun w hw => by
        change 0 ≤ side b a w
        rw [side_flip, hz w hw,neg_zero]) (side_convex b a) h
    rw [side_flip,neg_nonneg] at hm
    exact le_antisymm hm hp
  have hm := measure_mono_null hh (ae_iff.mp (side_ae_ne hs))
  change volume.real (convexHull ℝ Q) = 0
  rw [Measure.real,hm,ENNReal.toReal_zero]

/-- The base has length dist b a. The two points may occur in either
order on their common height line, and either the height or the top
length may be zero. -/
theorem trapezoid_area (hab : b ≠ a) (hh : 0 ≤ H)
    (hc : det (c-a) (b-a) = dist b a * H) (hd : det (d-a) (b-a) = dist b a * H) :
    area (convexHull ℝ ({a,b,c,d} : Set ℂ)) = (dist b a + dist d c) * H / 2 := by
  rcases hh.eq_or_lt with h | h
  · subst H
    rw [flat_area hab (by rw [side_neg,hc,mul_zero,neg_zero])
        (by rw [side_neg,hd,mul_zero,neg_zero])]
    ring
  have hm := mul_pos (dist_pos.mpr hab) h
  have hc' : 0 < det (c-a) (b-a) := hc.trans_gt hm
  have he : det (d-c) (b-a) = 0 := by
    rw [show d-c = d-a-(c-a) by abel,sub_det,hd,hc,sub_self]
  obtain ⟨t,ht⟩ : ∃ t : ℝ, d-c = t • (b-a) := by
    have e := decompose hc'.ne' (d-c)
    rw [he,zero_div,zero_smul,zero_add] at e
    exact ⟨_,e⟩
  rcases le_total 0 t with ht' | ht'
  · exact ordered_area hc' ht' ht hc
  · have hd' : 0 < side a d b := hd.trans_gt hm
    have hp : c-d = -t • (b-a) := by rw [neg_smul,← ht,neg_sub]
    rw [Set.pair_comm c d,dist_comm d c]
    exact ordered_area hd' (neg_nonneg.mpr ht') hp hd

/-- Closed outer part of K at the directed edge from a to b. -/
def cap (K : Set ℂ) (a b : ℂ) := {z ∈ K | 0 ≤ det (z-a) (b-a)}

theorem convex_cap (hK : Convex ℝ K) (a b : ℂ) : Convex ℝ (cap K a b) := by
  have he : cap K a b = K ∩ {z | 0 ≤ side b a z} := by
    ext z
    change (z ∈ K ∧ 0 ≤ det (z-a) (b-a)) ↔ z ∈ K ∧ 0 ≤ side b a z
    rw [side_flip,side_neg,neg_neg]
  rw [he]
  exact hK.inter (side_convex _ _)

/-- The cap contains the entire closed trapezoid. Setting H = h - ε
gives the improvement in the closing observation. -/
theorem trapezoid (hK : Body K) (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) (hd : d ∈ K) (hab : b ≠ a) (hh : 0 ≤ H)
    (h₁ : det (c-a) (b-a) = dist b a * H)
    (h₂ : det (d-a) (b-a) = dist b a * H) :
    convexHull ℝ ({a,b,c,d} : Set ℂ) ⊆ cap K a b ∧
      area (convexHull ℝ ({a,b,c,d} : Set ℂ)) = (dist b a + dist d c) * H / 2 ∧
      (dist b a + dist d c) * H / 2 ≤ area (cap K a b) := by
  have hm := mul_nonneg (dist_nonneg (x := b) (y := a)) hh
  have hs : convexHull ℝ ({a,b,c,d} : Set ℂ) ⊆ cap K a b := by
    apply convexHull_min _ (convex_cap hK.convex a b)
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨ha,by simp⟩
    · exact ⟨hb,by simp⟩
    · exact ⟨hc,hm.trans_eq h₁.symm⟩
    · exact ⟨hd,hm.trans_eq h₂.symm⟩
  have he := trapezoid_area hab hh h₁ h₂
  have hf : cap K a b ⊆ K := fun _ hx => hx.1
  exact ⟨hs,he,he.symm.trans_le
    (measureReal_mono hs (measure_ne_top_of_subset hf hK.compact.measure_ne_top))⟩

end
end Pessimal.Tests
