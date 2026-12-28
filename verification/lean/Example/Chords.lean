module

public import Example.Faces

@[expose] public section

/- Identify the two extreme sections by a positive linear combination
   of their two support inequalities, giving uniqueness as well. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Real Set Metric Filter Topology
open scoped ComplexConjugate

variable {s : ℝ} {a b : ℂ}

theorem longest (s : ℝ) (ha : a ∈ H) (hb : b ∈ H) {r : ℝ}
    (he : a-b = r • V s) : r ≤ 1 := by
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.smul_re,smul_eq_mul,V] at hr
  apply le_of_mul_le_mul_right _ d_pos
  rw [← hr,one_mul,d]
  linarith [(H_band ha).2,(H_band hb).1]

theorem full_width (hs : |s| ≤ v) : Seg H (V s) (left s) :=
  ⟨left_mem hs,by rw [← width,add_sub_cancel]; exact H_right⟩

theorem direction (hs : |s| ≤ v) : z s ∈ frontier (sym H) := by
  have hz : z s ∈ sym H := ⟨1,H_right,_,left_mem hs,by rw [width,twice_z]⟩
  refine ⟨subset_closure hz,?_⟩
  intro hi
  have he : ∀ᶠ (r : ℝ) in 𝓝[>] (0:ℝ), z s + (r:ℂ) ∈ interior (sym H) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
      (show Continuous (fun r : ℝ => z s + (r:ℂ)) by fun_prop)).mem_nhds (by simpa using hi))
  obtain ⟨r,hr,hw⟩ := (eventually_mem_nhdsWithin.and he).exists
  obtain ⟨x,hx,y,hy,h⟩ := interior_subset hw
  rw [mul_add,twice_z] at h
  have h' := congrArg Complex.re h
  simp only [Complex.sub_re,two_mul,Complex.add_re,V,Complex.ofReal_re,d] at h'
  linarith [(H_band hx).2,(H_band hy).1, show 0 < r from hr]

theorem upper_chord (hs : |s| ≤ 15/100) : Seg H (z s) (p s) :=
  ⟨(facep hs).mem,by rw [p_end]; exact (faceP hs).mem⟩

theorem lower_chord (hs : |s| ≤ 15/100) : Seg H (z s) (q s) :=
  ⟨(faceq hs).mem,by rw [q_end]; exact (faceQ hs).mem⟩

theorem upper_section (hs : |s| ≤ 15/100) (r : ℝ) :
    p s + r • z s ∈ H ↔ r ∈ Icc (0:ℝ) 1 := by
  constructor
  · intro ha
    have h := side5.le ha
    have k := side3.le ha
    have e := (faceP hs).eq
    rw [← p_end,normal_add] at e
    rw [normal_add,normal_smul,(facep hs).eq] at h
    rw [normal_add,normal_smul] at k
    constructor
    · apply le_of_mul_le_mul_right _ (neg_pos.mpr (z_neg hs))
      linarith only [h]
    · apply le_of_mul_le_mul_right _ (z_pos hs)
      linarith only [k,e]
  · rintro ⟨hr,hr'⟩
    have he := H_body.convex (upper_chord hs).1 (upper_chord hs).2
      (sub_nonneg.mpr hr') hr (by ring)
    rwa [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul] at he

theorem lower_section (hs : |s| ≤ 15/100) (r : ℝ) :
    q s + r • z s ∈ H ↔ r ∈ Icc (0:ℝ) 1 := by
  rw [q_eq]
  have h := upper_section (s := -s) (by rwa [abs_neg]) r
  constructor
  · intro ha
    apply h.mp
    simpa only [map_add,RCLike.conj_smul,starRingEnd_self_apply,z_conj] using conjugate ha
  · intro hr
    simpa only [map_add,RCLike.conj_smul,z_conj,neg_neg] using conjugate (h.mpr hr)

theorem normals_inj (h3 : normal (3*t) a = normal (3*t) b)
    (h5 : normal (5*t) a = normal (5*t) b) : a = b := by
  have hp : 0 < sin (5*t) := by linarith [s5.1]
  unfold normal at h3 h5
  have h : a.re = b.re := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [congrArg (fun r : ℝ => r*(a.re-b.re)) cross35,
      congrArg (fun r : ℝ => r*sin (5*t)) h3,congrArg (fun r : ℝ => r*sin (3*t)) h5]
  rw [h] at h5
  exact Complex.ext h (mul_left_cancel₀ hp.ne' (by linarith only [h5]))

theorem det_normals (x a b : ℂ) :
    sin (5*t) * (Pessimal.det x a - Pessimal.det x b) =
      (-normal (5*t) x) * (normal (3*t) a - normal (3*t) b) +
      normal (3*t) x * (normal (5*t) a - normal (5*t) b) := by
  unfold normal
  conv_lhs => rw [← cross35]
  unfold Pessimal.det
  ring

/-- The upper section is the unique maximizer of transverse height. -/
theorem upper_extreme (hs : |s| ≤ 15/100) (ha : Seg H (z s) a) :
    Pessimal.det (z s) a < Pessimal.det (z s) (p s) ∨ a = p s := by
  have h3 : normal (3*t) a ≤ normal (3*t) (p s) := by
    have h := side3.le ha.2
    have e := (faceP hs).eq
    rw [normal_add] at h
    rw [← p_end,normal_add] at e
    linarith only [h,e]
  have h5 : normal (5*t) a ≤ normal (5*t) (p s) := by
    rw [(facep hs).eq]
    exact side5.le ha.1
  by_cases he : a = p s
  · exact Or.inr he
  left
  have h : sin (5*t) * (Pessimal.det (z s) a - Pessimal.det (z s) (p s)) < 0 := by
    rw [det_normals]
    rcases h3.eq_or_lt with e|l
    · rw [e,sub_self,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg (z_pos hs) (sub_neg.mpr (h5.lt_of_ne
        (fun f => he (normals_inj e f))))
    · exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (neg_pos.mpr (z_neg hs)) (sub_neg.mpr l))
        (mul_nonpos_of_nonneg_of_nonpos (z_pos hs).le (sub_nonpos.mpr h5))
  exact sub_neg.mp (neg_of_mul_neg_right h (by linarith [s5.1]))

theorem lower_extreme (hs : |s| ≤ 15/100) (ha : Seg H (z s) a) :
    Pessimal.det (z s) (q s) < Pessimal.det (z s) a ∨ a = q s := by
  have hh : Seg H (z (-s)) (conj a) :=
    ⟨conjugate ha.1,by simpa only [map_add,z_conj] using conjugate ha.2⟩
  rcases upper_extreme (by rwa [abs_neg]) hh with h|h
  · left
    rw [q_eq]
    rw [← z_conj] at h
    simp only [Pessimal.det,Complex.conj_re,Complex.conj_im] at h ⊢
    linarith
  · right
    rw [q_eq,← h,starRingEnd_self_apply]

theorem transverse (x a b : ℂ) :
    Pessimal.det x (a-b) = Pessimal.det x a - Pessimal.det x b := by
  simp [Pessimal.det]
  ring

theorem chord_max (hs : |s| ≤ 15/100) (ha : Seg H (z s) a) (hb : Seg H (z s) b) :
    Pessimal.det (z s) (a-b) < Pessimal.det (z s) (p s-q s) ∨ (a = p s ∧ b = q s) := by
  rw [transverse,transverse]
  rcases upper_extreme hs ha with h|rfl <;> rcases lower_extreme hs hb with k|rfl
  · left; linarith
  · left; linarith
  · left; linarith
  · exact Or.inr ⟨rfl,rfl⟩

theorem F_extreme (hs : |s| ≤ 15/100) :
    F H (z s) = Pessimal.det (z s) (p s-q s) := by
  apply le_antisymm _ (H_body.det_le_F (upper_chord hs) (lower_chord hs))
  obtain ⟨a,b,ha,hb,he⟩ := H_body.exists_F_of_seg (upper_chord hs)
  rw [← he]
  rcases chord_max hs ha hb with h|⟨rfl,rfl⟩
  · exact h.le
  · exact le_rfl

theorem F_iff (hs : |s| ≤ 15/100) (ha : Seg H (z s) a) (hb : Seg H (z s) b) :
    Pessimal.det (z s) (a-b) = F H (z s) ↔ (a = p s ∧ b = q s) := by
  rw [F_extreme hs]
  constructor
  · intro he
    exact (chord_max hs ha hb).resolve_left he.not_lt
  · rintro ⟨rfl,rfl⟩; rfl

end
end Pessimal.Seven.Slide
