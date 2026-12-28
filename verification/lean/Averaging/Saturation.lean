module

public import Averaging.Repeat

@[expose] public section

/- A saturated family admits no further congruent copy. Extend an
arbitrary periodic family after passing to large enough periods. -/
namespace Pessimal.Averaging
noncomputable section
open Set Metric MeasureTheory

variable {K A : Set ℂ} {S T : Set (Set ℂ)} {a b : ℂ}

def Room (S : Set (Set ℂ)) (A : Set ℂ) : Prop :=
  ∀ B ∈ S, Disjoint (interior B) (interior A)

def Saturated (K : Set ℂ) (S : Set (Set ℂ)) : Prop :=
  ∀ e : ℂ ≃ᵢ ℂ, ¬ Room S (e '' K)

theorem Saturated.meets (h : Saturated K S) (e : ℂ ≃ᵢ ℂ) :
    ∃ B ∈ S, (interior B ∩ interior (e '' K)).Nonempty := by
  by_contra hn
  apply h e
  intro B hB
  exact disjoint_left.mpr (fun x hx hx' => hn ⟨B,hB,x,hx,hx'⟩)

theorem Saturated.maximal (h : Saturated K S) (ht : Family K T) (hs : S ⊆ T) : T = S := by
  apply Subset.antisymm _ hs
  intro A hA
  by_contra hn
  obtain ⟨e,rfl⟩ := ht.1 A hA
  exact h e (fun B hB => ht.2 (hs hB) hA (fun he => hn (he ▸ hB)))

theorem Room.shift (hr : Room S A) (h : Periods S a b) (n : ℤ × ℤ) :
    Room S (translate (periodVec a b n) A) := by
  intro B hB
  rw [← show translate (periodVec a b n) '' S = S from h.shift n] at hB
  obtain ⟨C,hC,rfl⟩ := hB
  rw [interior_translate,interior_translate]
  exact disjoint_image_of_injective (add_right_injective _) (hr C hC)

/-- Add the entire orbit of one extra copy. Every new copy has disjoint
interior from every old one, with positive improvement in disk density. -/
theorem insert_orbit (hK : Body K) (hs : Family K S) (hp : Periods S a b)
    (hw : Wide a b (diam K)) (e : ℂ ≃ᵢ ℂ) (hr : Room S (e '' K)) :
    let T := S ∪ repeats a b {e '' K}
    S ⊂ T ∧ Family K T ∧ Periods T a b ∧ ∀ c, densityOf S c < densityOf T c := by
  intro T
  have he : Family K {e '' K} :=
    ⟨by rintro _ rfl; exact ⟨e,rfl⟩,pairwiseDisjoint_singleton _ _⟩
  have hw' : Wide a b (diam (e '' K)) := by rwa [e.diam_image]
  have hd : Separated a b (⋃₀ ({e '' K} : Set (Set ℂ))) := by
    rw [sUnion_singleton]
    exact wide_separated (copy_body hK e).compact.isBounded hw'
  have hf := repeats_family he hd
  have ht : Family K T := by
    refine ⟨?_,hs.2.union hf.2 ?_⟩
    · rintro B (hB|hB)
      · exact hs.1 B hB
      · exact hf.1 B hB
    · intro B hB C hC _
      obtain ⟨n,_,rfl,rfl⟩ := mem_repeats.mp hC
      exact hr.shift hp n B hB
  have htp := hp.union (repeats_periods hp.indep {e '' K})
  have hst : S ⊂ T := by
    refine ⟨subset_union_left,fun hn => ?_⟩
    have hm : e '' K ∈ S := hn (Or.inr (subset_repeats _ _ _ (mem_singleton _)))
    obtain ⟨z,hz⟩ := (copy_body hK e).interior_nonempty
    exact disjoint_left.mp (hr _ hm) hz hz
  exact ⟨hst,ht,htp,hp.density_lt hK hs ht htp hst⟩

/-- Maximizing the integer orbit count terminates the insertion argument.
Even a single insertion would be repeatable, so this is saturation with
respect to unrestricted single copies. -/
theorem Periods.complete (hp : Periods S a b) (hK : Body K) (hs : Family K S)
    (hw : Wide a b (diam K)) :
    ∃ T, S ⊆ T ∧ Family K T ∧ Periods T a b ∧ Saturated K T := by
  let M : Set ℕ := {n | ∃ T, S ⊆ T ∧ Family K T ∧ Periods T a b ∧ count T a b = n}
  have hM : M.Finite := by
    apply (finite_le_nat ⌊|det a b| / area K⌋₊).subset
    rintro n ⟨T,_,ht,htp,rfl⟩
    exact Nat.le_floor (htp.count_bound hK ht)
  have h0 : hM.toFinset.Nonempty :=
    ⟨count S a b,hM.mem_toFinset.mpr ⟨S,Subset.rfl,hs,hp,rfl⟩⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image hM.toFinset id h0
  obtain ⟨T,hst,ht,htp,rfl⟩ := hM.mem_toFinset.mp hm
  refine ⟨T,hst,ht,htp,fun e hr => ?_⟩
  obtain ⟨hu,hf,hup,_⟩ := insert_orbit hK ht htp hw e hr
  exact (htp.count_lt hK hf hup hu).not_ge
    (hmax _ (hM.mem_toFinset.mpr ⟨_,hst.trans hu.1,hf,hup,rfl⟩))

/-- The final periods can be made longer than any specified threshold.
If S was already saturated then the extension is S itself. -/
theorem extend (hK : Body K) (hs : Family K S) (hp : DoublyPeriodic S) (D : ℝ) :
    ∃ T a b, S ⊆ T ∧ Family K T ∧ Periods S a b ∧ Periods T a b ∧ Wide a b D ∧
      Saturated K T ∧ (∀ c, densityOf S c ≤ densityOf T c) ∧
      (S ≠ T → ∀ c, densityOf S c < densityOf T c) := by
  obtain ⟨a,b,h⟩ := periodic_iff.mp hp
  obtain ⟨k,_,hp',hw⟩ := h.sparse (max D (diam K))
  obtain ⟨T,hst,ht,htp,hT⟩ := hp'.complete hK hs
    (fun n hn => (le_max_right _ _).trans_lt (hw n hn))
  have hstrict : S ≠ T → ∀ c, densityOf S c < densityOf T c :=
    fun hn => hp'.density_lt hK hs ht htp (ssubset_iff_subset_ne.mpr ⟨hst,hn⟩)
  refine ⟨T,_,_,hst,ht,hp',htp,fun n hn => (le_max_left _ _).trans_lt (hw n hn),
    hT,?_,hstrict⟩
  intro c
  rcases eq_or_ne S T with he | he
  · rw [he]
  · exact (hstrict he c).le

/-- Periodic maximizers are saturated even when compared only with
other periodic packings. -/
theorem saturated_of_max (hK : Body K) (hs : Family K S) (hp : DoublyPeriodic S)
    {c : ℝ → ℂ} (hmax : ∀ T, Family K T → DoublyPeriodic T → densityOf T c ≤ densityOf S c) :
    Saturated K S := by
  obtain ⟨T,a,b,_,ht,_,htp,_,hT,_,hstrict⟩ := extend hK hs hp 10
  have he : S = T := by
    by_contra hn
    exact (hstrict hn c).not_ge (hmax T ht htp.periodic)
  exact he.symm ▸ hT

theorem saturated_of_density (hK : Body K) (hs : Family K S) (hp : DoublyPeriodic S)
    {c : ℝ → ℂ} (hd : densityOf S c = packingDensity K) : Saturated K S := by
  apply saturated_of_max hK hs hp (c := c)
  intro T ht htp
  rw [hd,show densityOf T c = densityOf T (fun _ => 0) from
    (density_limit hK ht htp c (fun _ => 0)).limsup_eq]
  exact ht.le_density

end
end Pessimal.Averaging
