module

public import PeriodicMesh.Nearest

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

namespace Delaunay
variable {C D : Pt} {x : ℂ}

/-- The value of the lower envelope at y for the point x in the
plane. Its maximum is attained precisely when x lies in the convex
hull of the sites nearest to y. -/
def value (A : PlanePacking) (x : ℂ) (y : Pt) := radiusSq A y - d2 y (toPt x)

theorem min_formula (hs : Saturated H (copies A)) (x : ℂ) (C : Pt) :
    IsLeast {t | ∃ p ∈ A.centers, t = d2 C p - d2 C (toPt x)} (value A x C) := by
  obtain ⟨z,hz,hz'⟩ := (attained hs C).1
  refine ⟨⟨_,hz,by rw [hz']; rfl⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact sub_le_sub (radius_le C hp) le_rfl

private theorem hull_support {S U : Set ℂ} (l : ℂ →L[ℝ] ℝ) (b : ℝ)
    (h : ∀ z ∈ S, l z ≤ b ∧ (l z = b → z ∈ U)) :
    ∀ z ∈ convexHull ℝ S, l z ≤ b ∧ (l z = b → z ∈ convexHull ℝ (S ∩ U)) := by
  let V := convexHull ℝ (S ∩ U)
  let W := {z | l z ≤ b ∧ (l z = b → z ∈ V)}
  have sub : S ⊆ W := by
    intro z hz
    exact ⟨(h z hz).1,fun he => subset_convexHull ℝ _ ⟨hz,(h z hz).2 he⟩⟩
  have hw : Convex ℝ W := by
    intro x hx y hy s t hs ht hst
    obtain ⟨hx,hx'⟩ := hx
    obtain ⟨hy,hy'⟩ := hy
    change l (s • x + t • y) ≤ b ∧ (l (s • x + t • y) = b → s • x + t • y ∈ V)
    rcases hs.eq_or_lt with he|hs
    · rw [← he,zero_add] at hst
      simpa only [← he,hst,zero_smul,one_smul,zero_add] using And.intro hy hy'
    rcases ht.eq_or_lt with he|ht
    · rw [← he,add_zero] at hst
      simpa only [← he,hst,zero_smul,one_smul,add_zero] using And.intro hx hx'
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left hx hs.le
    have h₂ := mul_le_mul_of_nonneg_left hy ht.le
    have hh := congrArg (fun u => u*b) hst
    refine ⟨by linarith only [h₁,h₂,hh],?_⟩
    intro he
    have ha : l x = b := mul_left_cancel₀ hs.ne' (by linarith only [hh,h₁,h₂,he])
    have hb : l y = b := mul_left_cancel₀ ht.ne' (by linarith only [hh,h₁,h₂,he])
    exact convex_convexHull ℝ _ (hx' ha) (hy' hb) hs.le ht.le hst
  exact fun _ hz => convexHull_min sub hw hz

private def slope (C D : Pt) : ℂ →L[ℝ] ℝ :=
  (2*D.x - 2*C.x) • Complex.reCLM + (2*D.y - 2*C.y) • Complex.imCLM

private def level (A : PlanePacking) (C D : Pt) :=
  pointSize D - radiusSq A D - (pointSize C - radiusSq A C)

private theorem difference (A : PlanePacking) (C D : Pt) (x : ℂ) :
    value A x D - value A x C = slope C D x - level A C D := by
  change _ = ((2*D.x-2*C.x)*x.re+(2*D.y-2*C.y)*x.im) - level A C D
  unfold value level pointSize d2 toPt
  dsimp
  ring

private theorem support (A : PlanePacking) (C D : Pt) :
    ∀ x ∈ tile A C, slope C D x ≤ level A C D ∧
      (slope C D x = level A C D → x ∈ convexHull ℝ (sites A C ∩ sites A D)) := by
  apply hull_support
  rintro x ⟨hx,he⟩
  have hd := radius_le D hx
  have eq := difference A C D x
  unfold value at eq
  exact ⟨by linarith only [eq,he,hd],fun h => ⟨hx,by linarith only [eq,he,h]⟩⟩

theorem maximizes (hx : x ∈ tile A C) (D : Pt) : value A x D ≤ value A x C := by
  rw [← sub_nonpos, difference]
  exact sub_nonpos.mpr (support A C D x hx).1

theorem mem_iff_maximizes (hp : Seven.Periods A a b) (hs : Saturated H (copies A))
    (C : Pt) (x : ℂ) :
    x ∈ tile A C ↔ ∀ D, value A x D ≤ value A x C := by
  refine ⟨fun hx => maximizes hx,?_⟩
  intro h
  obtain ⟨D,hd⟩ := covers hp hs x
  have hv := (maximizes hd C).antisymm (h D)
  have he : slope D C x = level A D C := sub_eq_zero.mp
    ((difference A D C x).symm.trans (sub_eq_zero.mpr hv))
  exact convexHull_mono inter_subset_right ((support A D C x hd).2 he)

private theorem equal_level (hx : x ∈ tile A C ∩ tile A D) :
    slope C D x = level A C D := by
  have he := (maximizes hx.1 D).antisymm (maximizes hx.2 C)
  exact sub_eq_zero.mp ((difference A C D x).symm.trans (sub_eq_zero.mpr he))

theorem common_hull (A : PlanePacking) (C D : Pt) :
    tile A C ∩ tile A D = convexHull ℝ (sites A C ∩ sites A D) := by
  apply Subset.antisymm
  · exact fun x hx => (support A C D x hx.1).2 (equal_level hx)
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

/-- The intersection is an exposed face on either side. -/
theorem common_face (A : PlanePacking) (C D : Pt) :
    IsExposed ℝ (tile A C) (tile A C ∩ tile A D) := by
  rintro ⟨x,hx⟩
  refine ⟨slope C D,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨hy.1,fun z hz => ?_⟩
    exact (support A C D z hz).1.trans_eq (equal_level hy).symm
  · rintro ⟨hy,h⟩
    have he := (support A C D y hy).1.antisymm ((equal_level hx).symm.trans_le (h _ hx.1))
    rw [common_hull]
    exact (support A C D y hy).2 he

theorem vertices (A : PlanePacking) (C : Pt) :
    (tile A C).extremePoints ℝ = sites A C := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hx' : x ∈ tile A C := subset_convexHull ℝ (sites A C) hx
  have ha : radiusSq A (toPt x) = 0 := by
    have h := site_of_min hx.1 (C := toPt x) (fun q _ => by rw [d2_self]; exact d2_nonneg _ _)
    exact h.2.symm.trans (d2_self _)
  have he : sites A (toPt x) = {x} := by
    ext y
    constructor
    · rintro ⟨_,hy⟩
      by_contra hn
      have hne : toPt x ≠ toPt y := fun h => hn (congrArg Pt.asC h.symm)
      exact (d2_pos hne).ne' (hy.trans ha)
    · rintro rfl
      exact ⟨hx.1,(d2_self _).trans ha.symm⟩
  have h := common_face A C (toPt x)
  rw [show tile A (toPt x) = {x} by rw [tile,he,convexHull_singleton],
    inter_singleton_of_mem hx'] at h
  exact isExtreme_singleton.mp h.isExtreme

end Delaunay

end
end Pessimal.Averaging.H7
