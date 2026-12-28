module

public import PeriodicMesh.Basic

@[expose] public section

/- A patch of radius four suffices. A center strictly within distance
   two of a point two units along a ray belongs to the patch and rules
   out any empty disk tangent at its origin with center farther along. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Heptagon hiding Family densityOf turn det
open Seven (H copies)
open Real

variable {A : PlanePacking} {a b : ℂ} {p q r : Pt}

theorem near_direction (hs : Saturated H (copies A)) (p : Pt)
    {v w : ℝ} (hu : v^2+w^2 = 1) :
    ∃ x ∈ near A p, d2 p x < 4 * step p v w x := by
  let z : Pt := ⟨p.x+2*v,p.y+2*w⟩
  have hd : d2 p z = 4 := by unfold d2 z; dsimp; linarith only [hu]
  obtain ⟨x,hx,h⟩ := covering hs z
  have he : d2 z x = d2 p x+4-4*step p v w x := by
    unfold d2 step z
    dsimp
    linarith only [hu]
  have hb := d2_triangle p x z
  rw [d2_symm x z] at hb
  exact ⟨x,mem_near.mpr ⟨hx,by linarith only [hb,hd,h]⟩,by linarith only [he,h]⟩

theorem near_radius (hs : Saturated H (copies A)) {o : Pt}
    (hm : ∀ x ∈ near A p, d2 o p ≤ d2 o x) : d2 o p < 4 := by
  by_contra! h
  have hn : p ≠ o := by rintro rfl; norm_num at h
  have hl : 2 ≤ len p o := by
    apply (sq_le_sq₀ (by norm_num) (len_nonneg p o)).mp
    rw [len_sq,d2_symm]
    linarith only [h]
  let θ := arg p o
  obtain ⟨x,hx,he⟩ := near_direction hs p (cos_sq_add_sin_sq θ)
  have hp : 0 < step p (cos θ) (sin θ) x := by linarith only [he,d2_nonneg p x]
  have e : d2 o x - d2 o p =
      d2 p x - 2*len p o*step p (cos θ) (sin θ) x := by
    have eq : d2 o x - d2 o p = d2 p x - 2*Heptagon.inner p o x := by
      unfold d2 Heptagon.inner
      ring
    rw [eq]
    unfold Heptagon.inner step θ
    rw [(arg_eq hn).1,(arg_eq hn).2]
    ring
  linarith only [e,he,mul_le_mul_of_nonneg_right hl hp.le,hm x hx]

theorem near_nearest (hs : Saturated H (copies A)) {o : Pt}
    (hm : ∀ x ∈ near A p, d2 o p ≤ d2 o x) :
    ∀ x ∈ A.centers, d2 o p ≤ d2 o x := by
  intro x hx
  by_cases h : d2 p x ≤ 16
  · exact hm _ (mem_near.mpr ⟨hx,h⟩)
  have hd := d2_triangle p x o
  rw [d2_symm p o,d2_symm x o] at hd
  linarith only [near_radius hs hm,hd,h]

namespace Triangulation

variable (T : Triangulation A a b)

/-- An incident lower facet already determines a genuine empty
    circumdisk for the entire infinite packing. -/
theorem face (hs : Saturated H (copies A)) (hd : Dart (near A p) T.height p q r) :
    Face A p q r := by
  have hp := (mem_near.mp hd.first).1
  obtain ⟨o,ho⟩ := hd.disk (T.local_gener p hp)
  exact ⟨hp,(mem_near.mp hd.second).1,(mem_near.mp hd.third).1,hd.ccw,o,
    ho.first.eq ho.second hd.first hd.second,ho.first.eq ho.third hd.first hd.third,
    near_nearest hs ho.first⟩

theorem face_at (hs : Saturated H (copies A)) (_hp : p ∈ A.centers)
    (hd : Dart (near A p) T.height q p r) : Face A q p r :=
  (T.face hs hd.rot).rotate.rotate

theorem inside (_T : Triangulation A a b) (hs : Saturated H (copies A)) (_hp : p ∈ A.centers) (hne : p ≠ q) :
    ∃ z ∈ near A p, 0 < Heptagon.turn p q z := by
  let θ := arg p q
  obtain ⟨z,hz,h⟩ := near_direction hs p
    (show (-sin θ)^2 + (cos θ)^2 = 1 by rw [neg_sq,sin_sq_add_cos_sq])
  have hp : 0 < step p (-sin θ) (cos θ) z := by linarith only [h,d2_nonneg p z]
  have e : Heptagon.turn p q z = len p q * step p (-sin θ) (cos θ) z := by
    rw [Heptagon.turn,(arg_eq hne).1,(arg_eq hne).2,step]
    unfold θ
    ring
  exact ⟨z,hz,e.symm ▸ mul_pos (len_pos hne) hp⟩

theorem outside (_T : Triangulation A a b) (hs : Saturated H (copies A)) (_hp : p ∈ A.centers) (hne : p ≠ q) :
    ∃ z ∈ near A p, 0 < Heptagon.turn q p z := by
  let θ := arg p q
  obtain ⟨z,hz,h⟩ := near_direction hs p
    (show (sin θ)^2 + (-cos θ)^2 = 1 by rw [neg_sq,sin_sq_add_cos_sq])
  have hp : 0 < step p (sin θ) (-cos θ) z := by linarith only [h,d2_nonneg p z]
  have e : Heptagon.turn q p z = len p q * step p (sin θ) (-cos θ) z := by
    rw [turn_rev,Heptagon.turn,(arg_eq hne).1,(arg_eq hne).2,step]
    unfold θ
    ring
  exact ⟨z,hz,e.symm ▸ mul_pos (len_pos hne) hp⟩

theorem first_dart (hs : Saturated H (copies A)) (hp : p ∈ A.centers) :
    ∃ q r, Dart (near A p) T.height p q r := by
  have hpack : Packed A.mark (near A p) :=
    fun x hx y hy => A.clear x (mem_near.mp hx).1 y (mem_near.mp hy).1
  have hm : p ∈ near A p := mem_near.mpr ⟨hp,by norm_num⟩
  refine (T.local_gener p hp).star hpack hm ?_ (fun _ _ hn => T.inside hs hp hn)
  obtain ⟨x,hx,h⟩ := near_direction hs p (show (1:ℝ)^2+0^2 = 1 by norm_num)
  exact ⟨x,hx,by rintro rfl; simp [step] at h⟩

theorem star_nonempty (hs : Saturated H (copies A)) (hp : p ∈ A.centers) :
    (T.star p).Nonempty := by
  obtain ⟨q,r,h⟩ := T.first_dart hs hp
  exact ⟨⟨p,q,r⟩,mem_star.mpr ⟨h,rfl⟩⟩

end Triangulation
end
end Pessimal.Averaging.H7
