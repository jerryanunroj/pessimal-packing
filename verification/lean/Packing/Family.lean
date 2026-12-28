module

public import Packing.Cell
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/- Euclidean packing families, ordinary and double-lattice density. -/
namespace Pessimal
noncomputable section
open scoped Pointwise
open Set Metric MeasureTheory Filter Topology

def translate (u : ℂ) (K : Set ℂ) : Set ℂ := (fun x => u+x) '' K

def turn (w : ℂ) (K : Set ℂ) : Set ℂ := (fun x => w-x) '' K

theorem turn_eq (w : ℂ) (K : Set ℂ) : turn w K = translate w (-K) := by
  unfold turn translate
  rw [← image_neg_eq_neg, image_image]
  simp only [sub_eq_add_neg]

@[simp] theorem translate_zero (K : Set ℂ) : translate 0 K = K := by
  simp [translate]

theorem translate_comp (v u : ℂ) (K : Set ℂ) :
    translate v (translate u K) = translate (v+u) K := by
  simp only [translate,image_image,add_assoc]

@[simp] theorem translate_union (u : ℂ) (A B : Set ℂ) :
    translate u (A ∪ B) = translate u A ∪ translate u B := image_union _ _ _

theorem translate_measurable (u : ℂ) {A : Set ℂ} (h : MeasurableSet A) :
    MeasurableSet (translate u A) := by
  rw [translate,image_add_left]
  exact h.preimage (by fun_prop)

@[simp] theorem volume_translate (u : ℂ) (A : Set ℂ) :
    volume (translate u A) = volume A := by
  rw [translate,image_add_left,measure_preimage_add]

@[simp] theorem area_translate (u : ℂ) (A : Set ℂ) :
    area (translate u A) = area A := by simp [area, Measure.real]

@[simp] theorem area_turn (w : ℂ) (K : Set ℂ) : area (turn w K) = area K := by
  rw [turn_eq,area_translate,← image_neg_eq_neg]
  change area ((-LinearMap.id : ℂ →ₗ[ℝ] ℂ) '' K) = _
  rw [area_linearMap_image]
  simp [det]

theorem interior_translate (u : ℂ) (A : Set ℂ) :
    interior (translate u A) = translate u (interior A) :=
  ((IsometryEquiv.addLeft u).toHomeomorph.image_interior A).symm

theorem turn_congruent (w : ℂ) (K : Set ℂ) : ∃ e : ℂ ≃ᵢ ℂ, e '' K = turn w K := by
  refine ⟨(IsometryEquiv.neg ℂ).trans (IsometryEquiv.addLeft w),?_⟩
  simp only [turn,sub_eq_add_neg]
  rfl

theorem interior_turn (w : ℂ) (K : Set ℂ) : interior (turn w K) = turn w (interior K) := by
  have he (A : Set ℂ) : turn w A =
      ((IsometryEquiv.neg ℂ).trans (IsometryEquiv.addLeft w)).toHomeomorph '' A := by
    simp only [turn,sub_eq_add_neg]
    rfl
  rw [he,he,Homeomorph.image_interior]

theorem Body.translate (u : ℂ) {K : Set ℂ} (h : Body K) : Body (Pessimal.translate u K) :=
  ⟨h.compact.image (by fun_prop), h.convex.translate u,
    by rw [interior_translate]; exact h.interior_nonempty.image _⟩

theorem Body.turn (w : ℂ) {K : Set ℂ} (h : Body K) : Body (Pessimal.turn w K) :=
  ⟨h.compact.image (by fun_prop), by rw [turn_eq]; exact h.convex.neg.translate w,
    by rw [interior_turn]; exact h.interior_nonempty.image _⟩

theorem Body.aedisjoint {A B : Set ℂ} (hA : Body A) (hB : Body B)
    (hd : Disjoint (interior A) (interior B)) : AEDisjoint volume A B := by
  have hs : A ∩ B ⊆ frontier A ∪ frontier B := by
    rintro x ⟨hx,hy⟩
    by_cases h : x ∈ interior A
    · exact Or.inr ⟨subset_closure hy, fun h' => disjoint_left.mp hd h h'⟩
    · exact Or.inl ⟨subset_closure hx,h⟩
  exact measure_mono_null hs (measure_union_null (hA.convex.addHaar_frontier volume)
    (hB.convex.addHaar_frontier volume))

/-- Arbitrary congruent copies with disjoint interiors. -/
def Family (K : Set ℂ) (S : Set (Set ℂ)) : Prop :=
  (∀ H ∈ S, ∃ e : ℂ ≃ᵢ ℂ, e '' K = H) ∧ S.PairwiseDisjoint interior

def fraction (A : Set ℂ) (c : ℂ) (R : ℝ) : ℝ :=
  area (A ∩ closedBall c R) / area (closedBall c R)

def densityOf (S : Set (Set ℂ)) (c : ℝ → ℂ) : ℝ :=
  limsup (fun R => fraction (⋃₀ S) (c R) R) atTop

theorem fraction_nonneg (A : Set ℂ) (c : ℂ) (R : ℝ) : 0 ≤ fraction A c R :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem fraction_le_one (A : Set ℂ) (c : ℂ) (R : ℝ) : fraction A c R ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono inter_subset_right (isCompact_closedBall c R).measure_ne_top)
    measureReal_nonneg

theorem densityOf_le_one (S : Set (Set ℂ)) (c : ℝ → ℂ) : densityOf S c ≤ 1 :=
  limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
    (Eventually.of_forall (fun R => fraction_nonneg (⋃₀ S) (c R) R)).frequently)
    (Eventually.of_forall fun R => fraction_le_one (⋃₀ S) (c R) R)

def packingDensity (K : Set ℂ) : ℝ :=
  sSup {d | ∃ S, Family K S ∧ densityOf S (fun _ => 0) = d}

theorem Family.le_density {K : Set ℂ} {S : Set (Set ℂ)} (h : Family K S) :
    densityOf S (fun _ => 0) ≤ packingDensity K :=
  le_csSup ⟨1, by rintro d ⟨T,_,rfl⟩; exact densityOf_le_one T _⟩ ⟨S,h,rfl⟩


/-- The two chosen period vectors are required to span the plane. -/
def periodVec (a b : ℂ) (n : ℤ × ℤ) : ℂ := (n.1:ℝ) • a + (n.2:ℝ) • b

@[simp] theorem periodVec_zero (a b : ℂ) : periodVec a b 0 = 0 := by simp [periodVec]

theorem periodVec_add (a b : ℂ) (n m : ℤ × ℤ) :
    periodVec a b (n+m) = periodVec a b n + periodVec a b m := by
  simp only [periodVec,Prod.fst_add,Prod.snd_add,Int.cast_add,add_smul]
  abel

theorem periodVec_sub (a b : ℂ) (n m : ℤ × ℤ) :
    periodVec a b (n-m) = periodVec a b n - periodVec a b m := by
  simp only [periodVec,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,sub_smul]
  abel

def DoublyPeriodic (S : Set (Set ℂ)) : Prop :=
  ∃ a b, det a b ≠ 0 ∧ ∀ n : ℤ × ℤ, translate (periodVec a b n) '' S = S

def doubleCopy (K : Set ℂ) (a b w : ℂ) (i : Bool × ℤ × ℤ) : Set ℂ :=
  translate (periodVec a b i.2) (if i.1 then turn w K else K)

/-- The indexing includes both cosets, so coincident copies are excluded. -/
def DoubleClear (K : Set ℂ) (a b w : ℂ) : Prop :=
  ∀ ⦃i j : Bool × ℤ × ℤ⦄, i ≠ j →
    Disjoint (interior (doubleCopy K a b w i)) (interior (doubleCopy K a b w j))

def DoubleLattice (K : Set ℂ) (S : Set (Set ℂ)) : Prop :=
  ∃ a b w, det a b ≠ 0 ∧ DoubleClear K a b w ∧ S = range (doubleCopy K a b w)

def dlDensity (K : Set ℂ) : ℝ :=
  sSup {d | ∃ S, DoubleLattice K S ∧ densityOf S (fun _ => 0) = d}

variable {K : Set ℂ} {S : Set (Set ℂ)} {a b w : ℂ}

theorem doubleCopy_congruent (K : Set ℂ) (a b w : ℂ) (i : Bool × ℤ × ℤ) :
    ∃ e : ℂ ≃ᵢ ℂ, e '' K = doubleCopy K a b w i := by
  rcases i with ⟨r,n⟩
  cases r
  · exact ⟨IsometryEquiv.addLeft (periodVec a b n),rfl⟩
  · obtain ⟨e,he⟩ := turn_congruent w K
    refine ⟨e.trans (IsometryEquiv.addLeft (periodVec a b n)),?_⟩
    change _ = translate (periodVec a b n) (turn w K)
    rw [← he,translate,image_image]
    rfl

theorem Body.doubleCopy (h : Body K) (a b w : ℂ) (i : Bool × ℤ × ℤ) :
    Body (Pessimal.doubleCopy K a b w i) := by
  unfold Pessimal.doubleCopy
  apply Body.translate
  split
  · exact h.turn _
  · exact h

theorem DoubleLattice.family (h : DoubleLattice K S) : Family K S := by
  obtain ⟨a,b,w,_,hd,rfl⟩ := h
  constructor
  · rintro _ ⟨i,rfl⟩
    exact doubleCopy_congruent _ _ _ _ _
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact hd (fun h => hne (congrArg _ h))

theorem DoubleLattice.periodic (h : DoubleLattice K S) : DoublyPeriodic S := by
  obtain ⟨a,b,w,hab,_,rfl⟩ := h
  refine ⟨a,b,hab,?_⟩
  intro n
  have he (r : Bool) (m : ℤ × ℤ) :
      translate (periodVec a b n) (doubleCopy K a b w (r,m)) =
        doubleCopy K a b w (r,n+m) := by
    simp only [doubleCopy,translate_comp,periodVec_add]
  ext H
  constructor
  · rintro ⟨_,⟨⟨r,m⟩,rfl⟩,rfl⟩
    exact ⟨_,(he r m).symm⟩
  · rintro ⟨⟨r,m⟩,rfl⟩
    exact ⟨_,⟨(r,m-n),rfl⟩,by rw [he,add_sub_cancel]⟩

theorem DoubleLattice.le_density (h : DoubleLattice K S) :
    densityOf S (fun _ => 0) ≤ dlDensity K :=
  le_csSup ⟨1, by rintro d ⟨T,_,rfl⟩; exact densityOf_le_one T _⟩ ⟨S,h,rfl⟩

theorem DoubleLattice.density_le (h : DoubleLattice K S) :
    dlDensity K ≤ packingDensity K :=
  csSup_le ⟨_,S,h,rfl⟩ (by rintro _ ⟨T,hT,rfl⟩; exact hT.family.le_density)

end
end Pessimal

