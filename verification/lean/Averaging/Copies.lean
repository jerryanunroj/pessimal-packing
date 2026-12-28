module

public import Packing.Periodic
public import Packing.Measurable
public import Packing.Similarity

@[expose] public section

/- Congruent copies and finite lists of representatives of their orbits.
For a general body there is no preferred center. Mark the lowest point
among the leftmost ones, a choice compatible with translations. -/
namespace Pessimal.Averaging
noncomputable section
open Set Metric MeasureTheory

variable {K A B : Set ℂ} {S T : Set (Set ℂ)} {a b x y : ℂ}

theorem area_pos (hK : Body K) : 0 < area K :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hK.interior_nonempty).trans_le
    (measure_mono interior_subset)).ne' hK.compact.measure_ne_top

theorem copy_body (hK : Body K) (e : ℂ ≃ᵢ ℂ) : Body (e '' K) :=
  hK.affine e.toRealAffineIsometryEquiv.toAffineEquiv

theorem copy_area (e : ℂ ≃ᵢ ℂ) (K : Set ℂ) : area (e '' K) = area K := by
  let f : Aff := e.toRealAffineIsometryEquiv.toAffineEquiv
  have h := affine_area f (closedBall 0 1)
  change area (e '' closedBall 0 1) = _ at h
  rw [e.image_closedBall,area_disk _ zero_le_one,area_disk _ zero_le_one,one_pow,mul_one] at h
  have hd : |det (linPart f 1) (linPart f Complex.I)| = 1 := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    rw [one_mul,h.symm]
  change area (f '' K) = _
  rw [affine_area,hd,one_mul]

theorem member_body (hK : Body K) (hs : Family K S) (hA : A ∈ S) : Body A := by
  obtain ⟨e,rfl⟩ := hs.1 _ hA
  exact copy_body hK e

theorem member_area (hs : Family K S) (hA : A ∈ S) : area A = area K := by
  obtain ⟨e,rfl⟩ := hs.1 _ hA
  exact copy_area e K

theorem member_diam (hs : Family K S) (hA : A ∈ S) : diam A = diam K := by
  obtain ⟨e,rfl⟩ := hs.1 _ hA
  exact e.diam_image K

theorem copies_disjoint (hK : Body K) (hs : Family K S) (hA : A ∈ S) (hB : B ∈ S)
    (hne : A ≠ B) : AEDisjoint volume A B :=
  (member_body hK hs hA).aedisjoint (member_body hK hs hB) (hs.2 hA hB hne)

/-- The subfamily meeting any bounded region is finite. -/
theorem finite_meeting (hK : Body K) (hs : Family K S) (hA : Bornology.IsBounded A) :
    {B ∈ S | (B ∩ A).Nonempty}.Finite := by
  obtain ⟨r,hr⟩ := hA.subset_closedBall 0
  apply ((hs.finite_meeting hK 0 r).image (fun C : S => C.val)).subset
  rintro B ⟨hb,x,hx,hx'⟩
  exact ⟨⟨B,hb⟩,⟨x,hx,hr hx'⟩,rfl⟩

theorem finite_area (hK : Body K) (hs : Family K S) (ht : T.Finite) (hst : T ⊆ S) :
    area (⋃₀ T) = T.ncard * area K := by
  have he : ⋃₀ T = ⋃ A ∈ ht.toFinset, A := by simp [sUnion_eq_biUnion]
  have hm (A : Set ℂ) (hA : A ∈ ht.toFinset) := member_body hK hs (hst (ht.mem_toFinset.mp hA))
  have hv : area (⋃ A ∈ ht.toFinset, A) = ∑ A ∈ ht.toFinset, area A :=
    measureReal_biUnion_finset₀ (fun _ hA _ hB hne =>
      copies_disjoint hK hs (hst (ht.mem_toFinset.mp hA)) (hst (ht.mem_toFinset.mp hB)) hne)
      (fun _ hA => (hm _ hA).compact.measurableSet.nullMeasurableSet)
      (fun _ hA => (hm _ hA).compact.measure_ne_top)
  rw [he,hv,ncard_eq_toFinset_card T ht]
  calc
    _ = ∑ _ ∈ ht.toFinset, area K :=
      Finset.sum_congr rfl (fun _ h => member_area hs (hst (ht.mem_toFinset.mp h)))
    _ = _ := by simp

structure Mark (A : Set ℂ) (x : ℂ) : Prop where
  mem : x ∈ A
  left : ∀ y ∈ A, x.re ≤ y.re
  low : ∀ y ∈ A, y.re = x.re → x.im ≤ y.im

theorem mark_exists (hA : Body A) : ∃ x, Mark A x := by
  obtain ⟨p,hp,h⟩ := hA.compact.exists_isMinOn
    (hA.interior_nonempty.mono interior_subset) Complex.continuous_re.continuousOn
  have hc : IsCompact (A ∩ {x | x.re = p.re}) :=
    hA.compact.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  obtain ⟨x,⟨hx,hx'⟩,hl⟩ := hc.exists_isMinOn ⟨p,hp,rfl⟩ Complex.continuous_im.continuousOn
  change x.re = p.re at hx'
  exact ⟨x,hx,fun _ hy => hx'.trans_le (h hy),fun _ hy he => hl ⟨hy,he.trans hx'⟩⟩

theorem Mark.unique (hx : Mark A x) (hy : Mark A y) : x = y := by
  have he := le_antisymm (hx.left _ hy.mem) (hy.left _ hx.mem)
  exact Complex.ext he (le_antisymm (hx.low _ hy.mem he.symm) (hy.low _ hx.mem he))

theorem Mark.shift (hx : Mark A x) (u : ℂ) : Mark (translate u A) (u+x) := by
  refine ⟨⟨x,hx.mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact add_le_add_right (hx.left y hy) _
  · rintro _ ⟨y,hy,rfl⟩ he
    exact add_le_add_right (hx.low y hy (add_left_cancel he)) _

def representatives (S : Set (Set ℂ)) (a b : ℂ) : Set (Set ℂ) :=
  {A ∈ S | ∃ x ∈ cell a b, Mark A x}

def count (S : Set (Set ℂ)) (a b : ℂ) : ℕ := (representatives S a b).ncard

theorem finite_representatives (hK : Body K) (hs : Family K S) (a b : ℂ) :
    (representatives S a b).Finite := by
  apply (finite_meeting hK hs (cell_bounded a b)).subset
  rintro A ⟨ha,x,hx,h⟩
  exact ⟨ha,x,h.mem,hx⟩

theorem mark_unique {n m : ℤ × ℤ} (h : det a b ≠ 0)
    (hA : A ∈ representatives S a b) (hB : B ∈ representatives T a b)
    (he : translate (periodVec a b n) A = translate (periodVec a b m) B) :
    n = m ∧ A = B := by
  obtain ⟨_,x,hx,hm⟩ := hA
  obtain ⟨_,y,hy,hm'⟩ := hB
  have h₁ := hm.shift (periodVec a b n)
  rw [he] at h₁
  have h₂ := h₁.unique (hm'.shift (periodVec a b m))
  have hn : cellIndex h (periodVec a b n + x) = n :=
    (mem_translate_cell_iff h).mp ⟨_,hx,rfl⟩
  have ht : cellIndex h (periodVec a b m + y) = m :=
    (mem_translate_cell_iff h).mp ⟨_,hy,rfl⟩
  have e := hn.symm.trans ((congrArg (cellIndex h) h₂).trans ht)
  subst m
  have he' := congrArg (translate (-periodVec a b n)) he
  simpa only [translate_comp,neg_add_cancel,translate_zero] using And.intro (Eq.refl n) he'

end
end Pessimal.Averaging
