module

public import Packing.Delete
public import Packing.Admissible

@[expose] public section

/- A double lattice can also be defined by the unindexed union in the
article. If its two cosets coincide, passing to an index-two sublattice
gives a representation with no repetition and with exactly the same union
of copies as a family of sets. -/
namespace Pessimal
noncomputable section
open Set

variable {K : Set ℂ} {S : Set (Set ℂ)} {a b w : ℂ}

private theorem Body.unique_translate (hK : Body K) {x y : ℂ}
    (h : Pessimal.translate x K = Pessimal.translate y K) : x = y := by
  have he := congrArg (Pessimal.translate (-x)) h
  rw [translate_comp,translate_comp,neg_add_cancel,translate_zero] at he
  exact neg_add_eq_zero.mp (hK.no_translation he.symm)

private theorem pure_injective (hK : Body K) (hd : det a b ≠ 0) :
    Function.Injective (fun n => translate (periodVec a b n) K) := by
  intro n m he
  by_contra hn
  exact Grid.period_ne hd (sub_ne_zero.mpr hn) (by
    rw [periodVec_sub,hK.unique_translate he,sub_self])

private theorem cosets_disjoint (hn : ¬ ∃ n, turn w K = translate (periodVec a b n) K)
    (n m : ℤ × ℤ)
    (h : translate (periodVec a b n) (turn w K) = translate (periodVec a b m) K) : False := by
  have he := congrArg (translate (-periodVec a b n)) h
  rw [translate_comp,translate_comp,neg_add_cancel,translate_zero,add_comm,← sub_eq_add_neg,
    ← periodVec_sub] at he
  exact hn ⟨_,he⟩

private theorem indexed_injective (hK : Body K) (hd : det a b ≠ 0)
    (hn : ¬ ∃ n, turn w K = translate (periodVec a b n) K) :
    Function.Injective (doubleCopy K a b w) := by
  rintro ⟨r,n⟩ ⟨s,m⟩ he
  cases r <;> cases s
  · exact Prod.ext rfl (pure_injective hK hd he)
  · exact (cosets_disjoint hn m n he.symm).elim
  · exact (cosets_disjoint hn n m he).elim
  · exact Prod.ext rfl (pure_injective (hK.turn w) hd he)

private def splitIndex (i : Bool × ℤ × ℤ) : ℤ × ℤ :=
  (2*i.2.1 + if i.1 then 1 else 0,i.2.2)

private theorem split_injective : Function.Injective splitIndex := by
  rintro ⟨r,n,m⟩ ⟨s,p,q⟩ he
  cases r <;> cases s <;> simp [splitIndex] at he ⊢ <;> omega

private theorem split_surjective : Function.Surjective splitIndex := by
  rintro ⟨n,m⟩
  refine ⟨(decide (n%2=1),n/2,m),?_⟩
  apply Prod.ext
  · change 2*(n/2) + (if decide (n%2=1) then 1 else 0) = n
    simp only [decide_eq_true_eq]
    split <;> omega
  · rfl

private theorem pure_split (hw : turn w K = translate a K) (i : Bool × ℤ × ℤ) :
    doubleCopy K (2*a) b w i = translate (periodVec a b (splitIndex i)) K := by
  obtain ⟨r,n,m⟩ := i
  cases r <;> simp [doubleCopy,splitIndex,translate_comp,hw,periodVec] <;>
    congr 1 <;> ring

private theorem indexed_of_injective (h : Family K S)
    (hs : S = range (doubleCopy K a b w)) (hd : det a b ≠ 0)
    (hi : Function.Injective (doubleCopy K a b w)) : DoubleLattice K S := by
  subst S
  exact ⟨a,b,w,hd,fun i j hij => h.2 (mem_range_self i) (mem_range_self j)
    (fun e => hij (hi e)),rfl⟩

private theorem pure_double (hK : Body K) (h : Family K S)
    (hs : S = range (fun n => translate (periodVec a b n) K))
    (hd : det a b ≠ 0) (hw : turn w K = translate a K) : DoubleLattice K S := by
  have he : doubleCopy K (2*a) b w =
      (fun n => translate (periodVec a b n) K) ∘ splitIndex :=
    funext (pure_split hw)
  have hd' : det (2*a) b ≠ 0 := by
    rw [show det (2*a) b = 2*det a b by simp [det]; ring]
    exact mul_ne_zero two_ne_zero hd
  refine indexed_of_injective (a := 2*a) (b := b) (w := w) h ?_ hd' ?_
  · rw [he,split_surjective.range_comp,hs]
  · rw [he]
    exact (pure_injective hK hd).comp split_injective

theorem doubleLattice_iff (hK : Body K) :
    DoubleLattice K S ↔ Family K S ∧
      ∃ a b w, det a b ≠ 0 ∧ S = range (doubleCopy K a b w) := by
  constructor
  · intro h
    refine ⟨h.family,?_⟩
    obtain ⟨a,b,w,hd,_,hs⟩ := h
    exact ⟨a,b,w,hd,hs⟩
  rintro ⟨h,a,b,w,hd,hs⟩
  by_cases hn : ∃ n, turn w K = translate (periodVec a b n) K
  · obtain ⟨m,hm⟩ := hn
    have he : S = range (fun n => translate (periodVec a b n) K) := by
      rw [hs]
      ext T
      constructor
      · rintro ⟨⟨r,n⟩,rfl⟩
        cases r
        · exact ⟨n,rfl⟩
        · exact ⟨n+m,by simp [doubleCopy,hm,translate_comp,periodVec_add]⟩
      · rintro ⟨n,rfl⟩
        exact ⟨(false,n),rfl⟩
    apply pure_double (w := a-periodVec a b m+w) hK h he hd
    have hh : turn (a-periodVec a b m+w) K =
        translate (a-periodVec a b m) (turn w K) := by
      simp only [turn,translate,image_image,add_sub_assoc]
    rw [hh,hm,translate_comp,sub_add_cancel]
  · exact indexed_of_injective h hs hd (indexed_injective hK hd hn)

/-- The value of the supremum agrees with the direct two-coset
interpretation, including cases where the two sets of copies coincide. -/
theorem dlDensity_unindexed (hK : Body K) :
    dlDensity K = sSup {d | ∃ a b w : ℂ, det a b ≠ 0 ∧
      Family K (range (doubleCopy K a b w)) ∧
      densityOf (range (doubleCopy K a b w)) (fun _ => 0) = d} := by
  unfold dlDensity
  congr 1
  ext d
  constructor
  · rintro ⟨T,hT,he⟩
    obtain ⟨hf,a,b,w,hd,rfl⟩ := (doubleLattice_iff hK).mp hT
    exact ⟨a,b,w,hd,hf,he⟩
  · rintro ⟨a,b,w,hd,hf,he⟩
    exact ⟨_,(doubleLattice_iff hK).mpr ⟨hf,a,b,w,hd,rfl⟩,he⟩

end
end Pessimal
