module

public import Packing.Tiling

@[expose] public section

/- A packing has two independent periods exactly when it is invariant
under all shifts in a rank-two lattice. -/
namespace Pessimal
noncomputable section
open Set

variable {a b : ℂ} {S : Set (Set ℂ)} {K L : Set ℂ}

theorem independent_iff : LinearIndependent ℝ ![a,b] ↔ det a b ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro hs
    have hi : Function.Injective (columns a b) := by
      intro x y he
      have hz : columns a b (x-y) = 0 := by rw [map_sub,he,sub_self]
      obtain ⟨hr,hi⟩ := hs (x-y).re (x-y).im hz
      exact sub_eq_zero.mp (Complex.ext hr hi)
    let e := LinearEquiv.ofInjectiveEndo (columns a b) hi
    have hu := e.isUnit_det Complex.basisOneI Complex.basisOneI
    rw [LinearMap.det_toMatrix] at hu
    change IsUnit (LinearMap.det (columns a b)) at hu
    rwa [columns_det,isUnit_iff_ne_zero] at hu
  · intro h x y he
    have he' : columns a b ⟨x,y⟩ = 0 := he
    have hh := congrArg (coords h) he'
    rw [coords_columns,map_zero] at hh
    exact ⟨congrArg Complex.re hh,congrArg Complex.im hh⟩

def IsPeriod (S : Set (Set ℂ)) (u : ℂ) : Prop := translate u '' S = S

private theorem period_comp (S : Set (Set ℂ)) (a b : ℂ) :
    translate a '' (translate b '' S) = translate (a+b) '' S := by
  rw [image_image]
  simp only [translate_comp]

theorem IsPeriod.zero (S : Set (Set ℂ)) : IsPeriod S 0 := by
  rw [IsPeriod,show translate 0 = id from funext translate_zero,image_id]

theorem IsPeriod.add (ha : IsPeriod S a) (hb : IsPeriod S b) : IsPeriod S (a+b) := by
  rw [IsPeriod,← period_comp,show translate b '' S = S from hb]
  exact ha

theorem IsPeriod.neg (ha : IsPeriod S a) : IsPeriod S (-a) := by
  have he := period_comp S (-a) a
  rw [show translate a '' S = S from ha,neg_add_cancel] at he
  exact he.trans (IsPeriod.zero S)

theorem IsPeriod.multiple (h : IsPeriod S a) (k : ℤ) : IsPeriod S ((k:ℝ) • a) := by
  induction k using Int.induction_on with
  | zero => rw [Int.cast_zero,zero_smul]; exact IsPeriod.zero _
  | succ k ih => rw [Int.cast_add,Int.cast_one,add_smul,one_smul]; exact ih.add h
  | pred k ih =>
    rw [Int.cast_sub,Int.cast_one,sub_smul,one_smul,sub_eq_add_neg]
    exact ih.add h.neg

theorem doublyPeriodic_iff : DoublyPeriodic S ↔
    ∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b := by
  constructor
  · rintro ⟨a,b,h,hp⟩
    exact ⟨a,b,independent_iff.mpr h,
      by simpa [periodVec,IsPeriod] using hp (1,0),
      by simpa [periodVec,IsPeriod] using hp (0,1)⟩
  · rintro ⟨a,b,h,ha,hb⟩
    exact ⟨a,b,independent_iff.mp h,fun n => (ha.multiple n.1).add (hb.multiple n.2)⟩

theorem Family.of_isometry (h : Family L S) {e : ℂ ≃ᵢ ℂ} (he : e '' K = L) :
    Family K S := by
  refine ⟨?_,h.2⟩
  intro H hH
  obtain ⟨f,hf⟩ := h.1 H hH
  rw [← he,image_image] at hf
  exact ⟨e.trans f,hf⟩

end
end Pessimal

