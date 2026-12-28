module

public import Packing.Affine
public import Packing.Hausdorff
public import Mathlib.Analysis.Normed.Affine.MazurUlam

@[expose] public section

/- Scaling, changes of position and the observation disks. -/
namespace Pessimal
noncomputable section
open Set Filter Topology Metric

structure Similar (e : Aff) (r : ℝ) : Prop where
  pos : 0 < r
  distance : ∀ x y, dist (e x) (e y) = r * dist x y

variable {K L : Set ℂ} {S : Set (Set ℂ)} {e : Aff} {r : ℝ}

theorem Similar.symm (h : Similar e r) : Similar e.symm r⁻¹ := by
  refine ⟨inv_pos.mpr h.pos,?_⟩
  intro x y
  have he := h.distance (e.symm x) (e.symm y)
  rw [AffineEquiv.apply_symm_apply,AffineEquiv.apply_symm_apply] at he
  exact (inv_mul_cancel_left₀ h.pos.ne' _).symm.trans
    (congrArg (fun t => r⁻¹*t) he.symm)

def Similar.motion (h : Similar e r) (f : ℂ ≃ᵢ ℂ) : ℂ ≃ᵢ ℂ where
  toEquiv := e.symm.toEquiv.trans (f.toEquiv.trans e.toEquiv)
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e (f (e.symm x))) (e (f (e.symm y))) = _
    rw [h.distance,f.dist_eq,← h.distance,AffineEquiv.apply_symm_apply,
      AffineEquiv.apply_symm_apply]

theorem Similar.motion_image (h : Similar e r) (f : ℂ ≃ᵢ ℂ) (K : Set ℂ) :
    h.motion f '' (e '' K) = e '' (f '' K) := by
  rw [image_image,image_image]
  exact congrArg (fun g => g '' K) (funext fun x => by
    change e (f (e.symm (e x))) = _
    rw [AffineEquiv.symm_apply_apply])

theorem Similar.motion_copies (h : Similar e r) (f : ℂ ≃ᵢ ℂ) (S : Set (Set ℂ)) :
    mapCopies (h.motion f) (mapCopies e S) = mapCopies e (mapCopies f S) := by
  rw [mapCopies,mapCopies,mapCopies,mapCopies,image_image,image_image]
  exact congrArg (fun g => g '' S) (funext (h.motion_image f))

theorem Similar.family (h : Similar e r) (hs : Family K S) :
    Family (e '' K) (mapCopies e S) := by
  constructor
  · rintro _ ⟨T,hT,rfl⟩
    obtain ⟨f,rfl⟩ := hs.1 T hT
    exact ⟨h.motion f,h.motion_image f K⟩
  · rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ hn
    change Disjoint (interior (e '' A)) (interior (e '' B))
    rw [affine_interior,affine_interior]
    exact disjoint_image_of_injective e.injective
      (hs.2 hA hB (fun he => hn (congrArg _ he)))

theorem Similar.ball (h : Similar e r) (x : ℂ) (R : ℝ) :
    e '' closedBall x R = closedBall (e x) (r*R) := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  have he : e z ∈ e '' closedBall x R ↔ z ∈ closedBall x R := by
    constructor
    · rintro ⟨u,hu,hu'⟩
      exact e.injective hu' ▸ hu
    · exact fun hz => mem_image_of_mem _ hz
  rw [he,mem_closedBall,mem_closedBall,h.distance,
    mul_le_mul_iff_right₀ h.pos]

theorem Similar.fraction (h : Similar e r) (A : Set ℂ) (x : ℂ) (R : ℝ) :
    Pessimal.fraction (e '' A) (e x) (r*R) = Pessimal.fraction A x R := by
  rw [Pessimal.fraction,Pessimal.fraction,← h.ball,← image_inter e.injective,
    affine_area,affine_area,mul_div_mul_left _ _ (abs_ne_zero.mpr (affine_det_ne e))]

theorem Similar.density (h : Similar e r) (S : Set (Set ℂ)) (c : ℝ → ℂ) :
    densityOf (mapCopies e S) c = densityOf S (fun R => e.symm (c (r*R))) := by
  let g := fun R => Pessimal.fraction (⋃₀ mapCopies e S) (c R) R
  have he : limsup g atTop = limsup (g ∘ OrderIso.mulLeft₀ r h.pos) atTop := by
    rw [limsup_comp,OrderIso.map_atTop]
  unfold densityOf
  rw [he]
  congr 1
  funext R
  have hh := h.fraction (⋃₀ S) (e.symm (c (r*R))) R
  rw [AffineEquiv.apply_symm_apply,image_sUnion] at hh
  exact hh

theorem Similar.density_zero (h : Similar e r) (h0 : e 0 = 0) (S : Set (Set ℂ)) :
    densityOf (mapCopies e S) (fun _ => 0) = densityOf S (fun _ => 0) := by
  rw [h.density,show e.symm 0 = 0 from (congrArg e.symm h0.symm).trans (e.symm_apply_apply _)]

theorem Similar.packingDensity (h : Similar e r) (h0 : e 0 = 0) (K : Set ℂ) :
    Pessimal.packingDensity (e '' K) = Pessimal.packingDensity K := by
  unfold Pessimal.packingDensity
  congr 1
  ext d
  constructor
  · rintro ⟨S,hS,rfl⟩
    have hf := h.symm.family hS
    rw [show e.symm '' (e '' K) = K from e.toEquiv.symm_image_image K] at hf
    exact ⟨_,hf,h.symm.density_zero ((congrArg e.symm h0.symm).trans (e.symm_apply_apply _)) S⟩
  · rintro ⟨S,hS,rfl⟩
    exact ⟨_,h.family hS,h.density_zero h0 S⟩

theorem packingDensity_scale (K : Set ℂ) (hr : 0 < r) :
    packingDensity ((fun x => r • x) '' K) = packingDensity K := by
  let e := (LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne').toAffineEquiv
  have he : Similar e r := by
    refine ⟨hr,fun x y => ?_⟩
    change dist (r • x) (r • y) = _
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,dist_eq_norm]
  exact he.packingDensity (show r • (0:ℂ) = 0 from smul_zero _) K

theorem Similar.hausdorff (h : Similar e r) (hK : Body K) (hL : Body L)
    {η : ℝ} (hp : 0 < η) (hl : hausdorffDist K L < r*(η/2)) :
    hausdorffDist (e.symm '' K) (e.symm '' L) < η := by
  apply lt_of_le_of_lt _ (half_lt_self hp)
  apply hausdorffDist_le_of_mem_dist (half_pos hp).le
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx hl (hK.hausdorff_finite hL)
    refine ⟨_,mem_image_of_mem _ hy,?_⟩
    rw [h.symm.distance,inv_mul_le_iff₀ h.pos]
    exact hd.le
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hl (hK.hausdorff_finite hL)
    refine ⟨_,mem_image_of_mem _ hx,?_⟩
    rw [h.symm.distance,inv_mul_le_iff₀ h.pos,dist_comm]
    exact hd.le

theorem similarity_of_congruent_dilate (hr : 0 < r) (f : ℂ ≃ᵢ ℂ) :
    ∃ e : Aff, Similar e r ∧ ∀ x, e x = f (r • x) := by
  let e := (LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne').toAffineEquiv.trans
    f.toRealAffineIsometryEquiv.toAffineEquiv
  refine ⟨e,⟨hr,fun x y => ?_⟩,fun _ => rfl⟩
  change dist (f (r • x)) (f (r • y)) = _
  rw [f.dist_eq,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,dist_eq_norm]

end
end Pessimal
