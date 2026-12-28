module

public import Packing.Optimal
public import Packing.Periods
public import Universal.Inscribed

@[expose] public section

/- Invertible affine maps preserve double lattices, their disk densities
and the optimal double-lattice density. We keep track of the same whole
family under these maps. -/
namespace Pessimal
noncomputable section
open Set

abbrev Aff := ℂ ≃ᵃ[ℝ] ℂ

def mapCopies (e : ℂ → ℂ) (S : Set (Set ℂ)) : Set (Set ℂ) := image e '' S

theorem mapCopies_comp (e f : ℂ → ℂ) (S : Set (Set ℂ)) :
    mapCopies e (mapCopies f S) = mapCopies (e ∘ f) S := by
  simp only [mapCopies,image_image,Function.comp_def]

theorem mapCopies_undo (e : Aff) (S : Set (Set ℂ)) :
    mapCopies e (mapCopies e.symm S) = S := by
  simp only [mapCopies,image_image,AffineEquiv.apply_symm_apply]
  simp

def linPart (e : Aff) := e.linear.toContinuousLinearEquiv

theorem affine_add (e : Aff) (x y : ℂ) :
    e (x+y) = linPart e x + e y := e.map_vadd y x

theorem affine_zero (e : Aff) (x : ℂ) : e x = e 0 + linPart e x := by
  rw [add_comm,← affine_add,add_zero]

theorem affine_image (e : Aff) (K : Set ℂ) :
    e '' K = translate (e 0) (linPart e '' K) := by
  rw [translate,image_image]
  exact congrArg (fun f => f '' K) (funext (affine_zero e))

theorem affine_interior (e : Aff) (K : Set ℂ) :
    interior (e '' K) = e '' interior K := by
  rw [affine_image,affine_image,interior_translate]
  exact congrArg _ ((linPart e).toHomeomorph.image_interior K).symm

theorem affine_det_ne (e : Aff) : det (linPart e 1) (linPart e Complex.I) ≠ 0 := by
  intro he
  have h := det_linear_image (linPart e) ((linPart e).symm 1) ((linPart e).symm Complex.I)
  rw [he,zero_mul] at h
  simp [det] at h

theorem affine_area (e : Aff) (K : Set ℂ) :
    area (e '' K) = |det (linPart e 1) (linPart e Complex.I)| * area K := by
  rw [affine_image,area_translate]
  exact area_linear_image (linPart e).toLinearEquiv K

variable {K : Set ℂ} {a b w : ℂ} {S : Set (Set ℂ)}

theorem Body.affine (hK : Body K) (e : Aff) : Body (e '' K) := by
  rw [affine_image]
  exact (hK.frame_image (linPart e)).translate _

theorem Body.affine_delta (hK : Body K) (e : Aff) :
    delta (e '' K) = |det (linPart e 1) (linPart e Complex.I)| * delta K := by
  rw [affine_image,Pessimal.translate,(hK.frame_image (linPart e)).delta_translate,hK.delta_linear_image]

theorem Body.affine_dlDensity (hK : Body K) (e : Aff) : dlDensity (e '' K) = dlDensity K := by
  rw [(hK.affine e).dlDensity_eq,hK.dlDensity_eq,affine_area,hK.affine_delta,
    mul_left_comm (2:ℝ),mul_div_mul_left _ _ (abs_ne_zero.mpr (affine_det_ne e))]

theorem affine_translate (e : Aff) (a : ℂ) (K : Set ℂ) :
    e '' translate a K = translate (linPart e a) (e '' K) := by
  simp only [translate,image_image,affine_add]

theorem affine_turn (e : Aff) (w : ℂ) (K : Set ℂ) :
    e '' turn w K = turn (e w+e 0) (e '' K) := by
  simp only [turn,image_image]
  congr 1
  funext x
  have h := affine_add e x (w-x)
  rw [add_sub_cancel] at h
  rw [h,affine_zero e x]
  abel

theorem affine_doubleCopy (e : Aff) (K : Set ℂ) (a b w : ℂ) (i : Bool × ℤ × ℤ) :
    e '' doubleCopy K a b w i =
    doubleCopy (e '' K) (linPart e a) (linPart e b) (e w + e 0) i := by
  unfold doubleCopy
  rw [affine_translate,periodVec,map_add,map_smul,map_smul]
  cases i.1 <;> simp [periodVec,affine_turn]

theorem IsPeriod.affine (ha : IsPeriod S a) (e : Aff) : IsPeriod (mapCopies e S) (linPart e a) := by
  unfold IsPeriod mapCopies
  rw [image_image]
  have h := congrArg (fun T => image e '' T) ha
  simpa only [image_image,affine_translate] using h

theorem DoublyPeriodic.affine (hs : DoublyPeriodic S) (e : Aff) : DoublyPeriodic (mapCopies e S) := by
  obtain ⟨a,b,hd,ha,hb⟩ := doublyPeriodic_iff.mp hs
  refine doublyPeriodic_iff.mpr ⟨_,_,independent_iff.mpr ?_,ha.affine e,hb.affine e⟩
  rw [det_linear_image]
  exact mul_ne_zero (affine_det_ne e) (independent_iff.mp hd)

theorem DoubleClear.affine (h : DoubleClear K a b w) (e : Aff) :
    DoubleClear (e '' K) (linPart e a) (linPart e b) (e w + e 0) := by
  intro i j hij
  rw [← affine_doubleCopy,← affine_doubleCopy,affine_interior,affine_interior]
  exact disjoint_image_of_injective e.injective (h hij)

theorem DoubleLattice.affine (h : DoubleLattice K S) (e : Aff) :
    DoubleLattice (e '' K) (mapCopies e S) := by
  obtain ⟨a,b,w,hd,hc,rfl⟩ := h
  refine ⟨_,_,_,?_,hc.affine e,?_⟩
  · rw [det_linear_image]
    exact mul_ne_zero (affine_det_ne e) hd
  · rw [mapCopies,← range_comp]
    exact congrArg Set.range (funext (affine_doubleCopy e K a b w))

theorem DoubleLattice.affine_density (h : DoubleLattice K S) (hK : Body K) (e : Aff)
    (c c' : ℝ → ℂ) : densityOf (mapCopies e S) c = densityOf S c' := by
  obtain ⟨a,b,w,hd,hc,rfl⟩ := h
  have hd' : det (linPart e a) (linPart e b) ≠ 0 := by
    rw [det_linear_image]
    exact mul_ne_zero (affine_det_ne e) hd
  rw [mapCopies,← range_comp,show image e ∘ doubleCopy K a b w =
      doubleCopy (e '' K) (linPart e a) (linPart e b) (e w + e 0) from
    funext (affine_doubleCopy e K a b w),
    (hc.affine e).density (hK.affine e) hd',hc.density hK hd,affine_area,det_linear_image (linPart e) a b,abs_mul,
    mul_left_comm (2:ℝ),mul_div_mul_left _ _ (abs_ne_zero.mpr (affine_det_ne e))]

end
end Pessimal
