module

public import PeriodicMesh.Hulls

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

open Metric

private theorem len_dist (C p : Pt) : len C p = dist p.asC C.asC := by
  rw [len,Seven.d2_complex,dist_eq_norm,Real.sqrt_sq (norm_nonneg _)]

theorem site_dist (hs : Saturated H (copies A)) (hx : x ∈ sites A C) : dist x C.asC < 2 := by
  have h := hx.2.trans_lt (attained hs C).2
  rw [Seven.d2_complex,asC_toPt] at h
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp (by linarith only [h])

theorem tile_dist (hs : Saturated H (copies A)) (hx : x ∈ tile A C) : dist x C.asC < 2 :=
  mem_ball.mp (convexHull_min (fun _ hz => mem_ball.mpr (site_dist hs hz))
    (convex_ball C.asC 2) hx)

theorem diameter (hs : Saturated H (copies A)) {y : ℂ}
    (hx : x ∈ tile A C) (hy : y ∈ tile A C) : dist x y < 4 := by
  have hd := dist_triangle x C.asC y
  rw [dist_comm C.asC y] at hd
  linarith only [hd,tile_dist hs hx,tile_dist hs hy]

private theorem positioned (A : PlanePacking) (o x : ℂ) (R : ℝ)
    (hc : toPt x ∈ A.centers) (hx : dist x o ≤ R) : toPt x ∈ A.centersIn (toPt o) R := by
  refine A.mem_centersIn.mpr ⟨hc,Seven.inSquare_iff.mpr (Seven.square_of_len ?_)⟩
  rwa [len_dist,asC_toPt,asC_toPt]

theorem sites_finite (hs : Saturated H (copies A)) (C : Pt) : (sites A C).Finite := by
  apply (((A.centersIn C 2).finite_toSet).image Pt.asC).subset
  intro x hx
  exact ⟨_,positioned A C.asC x 2 hx.1 (site_dist hs hx).le,rfl⟩

/-- A bounded observation disk meets finitely many different nearest-site
hulls. Distinct possible circumcenters of the same hull contribute just
one hull. -/
theorem locally_finite (hs : Saturated H (copies A)) (o : ℂ) (R : ℝ) :
    {U ∈ range (tile A) | (U ∩ closedBall o R).Nonempty}.Finite := by
  let Q := (A.centersIn (toPt o) (R+4)).finite_toSet.image Pt.asC
  apply (Q.powerset.image (convexHull ℝ)).subset
  rintro _ ⟨⟨C,rfl⟩,x,hx,hx'⟩
  refine ⟨sites A C,?_,rfl⟩
  intro y hy
  have hy' : y ∈ tile A C := subset_convexHull ℝ _ hy
  have hd : dist y o ≤ R+4 := by
    linarith only [dist_triangle y x o,mem_closedBall.mp hx',diameter hs hy' hx]
  exact ⟨_,positioned A o y _ hy.1 hd,rfl⟩

/-- The function tends to negative infinity as the proposed center
goes to infinity. -/
theorem decay (hs : Saturated H (copies A)) (x : ℂ) (L : ℝ) :
    ∃ R, ∀ C : Pt, R < ‖C.asC‖ → value A x C < L := by
  refine ⟨‖x‖ + |L| + 5,?_⟩
  intro C h
  have hd : |L| + 5 < ‖x - C.asC‖ := by
    have ht := norm_sub_norm_le C.asC x
    rw [norm_sub_rev] at ht
    linarith only [ht,h]
  rw [value,Seven.d2_complex,asC_toPt]
  have hg := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ |L|+5) hd.le 2
  nlinarith only [hg,(attained hs C).2,neg_le_abs L,abs_nonneg L,sq_nonneg |L|]

def affineTerm (x : ℂ) (p y : Pt) :=
  2*(x.re-p.x)*y.x + 2*(x.im-p.y)*y.y + pointSize p - pointSize (toPt x)

theorem affine_eq (x : ℂ) (p y : Pt) :
    affineTerm x p y = d2 y p - d2 y (toPt x) := by
  unfold affineTerm d2 pointSize toPt
  dsimp
  ring

/-- A single finite list of affine functions gives the lower envelope
throughout a neighborhood of the proposed center. -/
theorem local_formula (hs : Saturated H (copies A)) (x z : ℂ) :
    ∃ F : Finset Pt, (∀ p ∈ F, p ∈ A.centers) ∧ ∀ y : Pt, dist y.asC z < 1 →
      IsLeast ((fun p => affineTerm x p y) '' (F : Set Pt)) (value A x y) := by
  refine ⟨A.centersIn (toPt z) 3,fun _ h => (A.mem_centersIn.mp h).1,?_⟩
  intro y hy
  obtain ⟨w,hw⟩ := (attained hs y).1
  have hd : dist w z ≤ 3 := by
    linarith only [dist_triangle w y.asC z,site_dist hs hw,hy]
  constructor
  · exact ⟨_,positioned A z w 3 hw.1 hd,by simp only [affine_eq,hw.2,value]⟩
  · rintro _ ⟨p,hp,rfl⟩
    simp only [affine_eq]
    exact (min_formula hs x y).2 ⟨p,(A.mem_centersIn.mp hp).1,rfl⟩

end Delaunay

end
end Pessimal.Averaging.H7
