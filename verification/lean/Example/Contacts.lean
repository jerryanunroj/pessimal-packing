module

public import Example.Faces

@[expose] public section

/- Exact contact sets for the four congruent copies in Figure 3.
   Every sloping contact is a nondegenerate interval, parametrized at
   unit speed about the midpoint of the two centers. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Real Set

def radius (θ : ℝ) (a b : ℂ) : ℝ := v - |tangent θ ((b-a)/2)|

structure SideContact (θ : ℝ) (a b : ℂ) : Prop where
  disjoint : Disjoint (interior (translate a H)) (interior (Pessimal.turn b H))
  pos : 0 < radius θ a b
  segment : translate a H ∩ Pessimal.turn b H =
    (fun r : ℝ => (a+b)/2 + r • along θ) '' Icc (-(radius θ a b)) (radius θ a b)

variable {s r θ : ℝ} {a b x y : ℂ}

theorem SideContact.midpoint (h : SideContact θ a b) :
    (a+b)/2 ∈ translate a H ∩ Pessimal.turn b H := by
  rw [h.segment]
  exact ⟨0,⟨neg_nonpos.mpr h.pos.le,h.pos.le⟩,by simp⟩

theorem SideContact.nontrivial (h : SideContact θ a b) :
    (translate a H ∩ Pessimal.turn b H).Nontrivial := by
  have hm := h.midpoint
  rw [h.segment] at hm ⊢
  refine ⟨_,hm,_,⟨radius θ a b,⟨by linarith [h.pos],le_rfl⟩,rfl⟩,?_⟩
  intro he
  have hh := congrArg (tangent θ) he
  rw [tangent_shift] at hh
  linarith [h.pos]

theorem SideContact.reflection (h : SideContact θ a b) (x : ℂ) :
    a+b-x ∈ translate a H ∩ Pessimal.turn b H ↔ x ∈ translate a H ∩ Pessimal.turn b H := by
  rw [h.segment]
  constructor <;> rintro ⟨r,⟨h₁,h₂⟩,he⟩ <;> refine ⟨-r,⟨by linarith,by linarith⟩,?_⟩
  · rw [← sub_sub_cancel (a+b) x,← he]; simp only [neg_smul]
    ring
  · rw [← he]; simp only [neg_smul]
    ring

theorem along_norm (θ : ℝ) : ‖along θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [along]
  linarith only [sin_sq_add_cos_sq θ]

private theorem overlap (m r : ℝ) : |m+r| ≤ v ∧ |m+ -r| ≤ v ↔
    r ∈ Icc (-(v-|m|)) (v-|m|) := by
  rw [abs_le,abs_le,mem_Icc]
  rcases le_total 0 m with h|h
  · rw [abs_of_nonneg h]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩; constructor <;> linarith
    · rintro ⟨h₁,h₂⟩; constructor <;> constructor <;> linarith
  · rw [abs_of_nonpos h]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩; constructor <;> linarith
    · rintro ⟨h₁,h₂⟩; constructor <;> constructor <;> linarith

private theorem support_sum (h : Face θ ((b-a)/2)) (he : a+x=b-y) :
    normal θ x + normal θ y = 2*u := by
  have eq : x+y=b-a := by linear_combination he
  have hc := h.eq
  rw [normal_half,← eq,normal_add] at hc
  linarith

theorem side_contact (h : Face θ ((b-a)/2)) : SideContact θ a b := by
  refine ⟨?_,sub_pos.mpr h.strict,?_⟩
  · rw [interior_translate,interior_turn,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    linarith only [support_sum h he.symm,h.side.lt hx,h.side.lt hy]
  · ext w
    let m := (b-a)/2
    have hm : normal θ m = u := h.eq
    have em (r : ℝ) : m + r • along θ ∈ H ↔ |tangent θ m + r| ≤ v := by
      rw [h.side.mem_iff (by rw [normal_shift,hm]),tangent_shift]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
      have hx' : normal θ x = normal θ m := by
        linarith only [support_sum h he.symm,h.side.le hx,h.side.le hy,hm]
      let r := tangent θ x - tangent θ m
      have ex : x = m + r • along θ :=
        h.side.inject (by rw [normal_shift,hx']) (by rw [tangent_shift]; unfold r; ring)
      have ey : y = m + (-r) • along θ := by
        rw [neg_smul]
        unfold m r at *
        linear_combination -he - ex
      rw [ex] at hx ⊢
      rw [ey] at hy
      refine ⟨r,(overlap (tangent θ m) r).mp ⟨(em r).mp hx,(em (-r)).mp hy⟩,?_⟩
      unfold m
      ring
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨h₁,h₂⟩ := (overlap (tangent θ m) r).mpr hr
      exact ⟨⟨_,(em r).mpr h₁,by unfold m; ring⟩,
        ⟨_,(em (-r)).mpr h₂,by rw [neg_smul]; unfold m; ring⟩⟩

theorem upper_left (hs : |s| ≤ 15/100) : SideContact (3*t) 0 (W s) :=
  side_contact (by rw [sub_zero]; exact faceP hs)
theorem upper_right (hs : |s| ≤ 15/100) : SideContact (5*t) (V s) (W s) :=
  side_contact (facep hs)
theorem lower_left (hs : |s| ≤ 15/100) : SideContact (-(3*t)) 0 (B s) :=
  side_contact (by rw [sub_zero]; exact faceQ hs)
theorem lower_right (hs : |s| ≤ 15/100) : SideContact (-(5*t)) (V s) (B s) :=
  side_contact (faceq hs)

theorem horizontal_contact (hs : |s| ≤ v) :
    H ∩ translate (V s) H = {1} := by
  ext x
  constructor
  · rintro ⟨hx,⟨y,hy,he⟩⟩
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,V,d] at hr
    have hx1 : x.re = 1 := by linarith [(H_band hx).2,(H_band hy).1]
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_bound hx) 2
    rw [Complex.sq_norm,Complex.normSq_apply,hx1] at hn
    have hx0 : x.im = 0 := by nlinarith
    exact Complex.ext hx1 hx0
  · rintro rfl
    exact ⟨H_right,_,left_mem hs,by dsimp; rw [← width,sub_add_cancel]⟩

theorem horizontal_disjoint (s : ℝ) :
    Disjoint (interior H) (interior (translate (V s) H)) := by
  rw [interior_translate,disjoint_left]
  rintro _ hx ⟨y,hy,rfl⟩
  have hh := (H_band (interior_subset hx)).2
  have h := sideπ.lt hy
  simp only [Complex.add_re,V,d] at hh
  simp [normal] at h
  linarith

theorem vertical_gap (s : ℝ) : (W s).im - (B s).im = 2*Y ∧ 2 < 2*Y := by
  rw [B_eq]
  simp only [W]
  constructor <;> linarith [Y_range.1]

theorem vertical_disjoint (s : ℝ) : Disjoint (Pessimal.turn (W s) H) (Pessimal.turn (B s) H) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hi := congrArg Complex.im he
  rw [Complex.sub_im,Complex.sub_im] at hi
  have h₁ := (Complex.abs_im_le_norm x).trans (norm_bound hx)
  have h₂ := (Complex.abs_im_le_norm y).trans (norm_bound hy)
  linarith only [hi,(vertical_gap s).1,(vertical_gap s).2,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

def four (s : ℝ) : Set (Set ℂ) :=
  {H, translate (V s) H, Pessimal.turn (W s) H, Pessimal.turn (B s) H}

theorem four_pack (hs : |s| ≤ 15/100) : Pessimal.Family H (four s) := by
  constructor
  · rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨IsometryEquiv.refl ℂ,by change id '' H = H; simp⟩
    · exact ⟨IsometryEquiv.addLeft (V s),rfl⟩
    · exact turn_congruent _ _
    · exact turn_congruent _ _
  · have h₁ := horizontal_disjoint s
    have h₂ := (upper_left hs).disjoint
    have h₃ := (lower_left hs).disjoint
    rw [translate_zero] at h₂ h₃
    have h₄ := (upper_right hs).disjoint
    have h₅ := (lower_right hs).disjoint
    have h₆ := (vertical_disjoint s).mono interior_subset interior_subset
    rintro _ (rfl|rfl|rfl|rfl) _ (rfl|rfl|rfl|rfl) h
    all_goals first | exact (h rfl).elim | assumption | apply Disjoint.symm; assumption

end
end Pessimal.Seven.Slide
