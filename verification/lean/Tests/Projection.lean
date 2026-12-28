module

public import Certificate.Chord

@[expose] public section

/- Projection of an arbitrary finite family of support inequalities. -/
namespace Pessimal.Tests
noncomputable section
open Set Cert

variable {ι κ : Type*} {K : Set ℂ} {P E : ι → ℂ} {d : ι → ℝ}

/-- Any valid upper bounds may be used, including the exact cap heights
times edge lengths. No polygonal structure is needed for projection. -/
def Supports (K : Set ℂ) (P E : ι → ℂ) (d : ι → ℝ) : Prop :=
  ∀ j, ∀ z ∈ K, det (z - P j) (E j) ≤ d j

theorem exists_heights (hK : Body K) (P E : ι → ℂ) (hp : ∀ j, P j ∈ K) :
    ∃ d, Supports K P E d ∧ (∀ j, 0 ≤ d j) ∧
      ∀ j, ∃ z ∈ K, det (z - P j) (E j) = d j := by
  have h (j : ι) := hK.compact.exists_isMaxOn ⟨P j, hp j⟩
    (f := fun z => det (z - P j) (E j)) (by unfold det; fun_prop)
  choose z hz hm using h
  refine ⟨fun j => det (z j - P j) (E j), fun j _ hw => hm j hw, ?_,
    fun j => ⟨z j,hz j,rfl⟩⟩
  intro j
  simpa using hm j (hp j)

theorem det_sum_smul (x : ℂ) (s : Finset κ) (c : κ → ℝ) (v : κ → ℂ) :
    det x (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k * det x (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, det_add, det_smul, ih]

/-- Formula (project). The index map j need not be injective. Each use
of an edge may take a different offset. -/
theorem projection (hs : Supports K P E d) (s : Finset κ) (j : κ → ι)
    (c : κ → ℝ) (Y : κ → ℂ) (Z O : ℂ)
    (hc : ∀ k ∈ s, 0 ≤ c k) (hY : ∀ k ∈ s, Z + Y k ∈ K) :
    det (Z - O) (∑ k ∈ s, c k • E (j k)) ≤
      ∑ k ∈ s, c k * (d (j k) + det (P (j k) - O - Y k) (E (j k))) := by
  rw [det_sum_smul]
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (hc k hk)
  have h := hs (j k) _ (hY k hk)
  simp only [sub_det,add_det] at h ⊢
  linarith only [h]

/-- Upper bound at an edge b between consecutive neighbors a and c,
with the origin at the beginning of b. -/
theorem single {a b c z : ℂ} (ha : det z a ≤ 0) (hc : det (z - b) c ≤ 0)
    (hab : 0 ≤ det a b) (hbc : 0 ≤ det b c) (hac : 0 < det a c) :
    det z b ≤ det a b * det b c / det a c :=
  (le_div_iff₀ hac).mpr (corner_height ha hc hab hbc)

def gap (P E : ι → ℂ) (k j : ι) : ℝ := det (P j - P k) (E j)

@[simp] theorem gap_self (P E : ι → ℂ) (k : ι) : gap P E k k = 0 := by simp [gap]

theorem gap_nonneg {j k : ι} (h : det (P k - P j) (E j) ≤ 0) :
    0 ≤ gap P E k j := by
  rw [gap,← neg_sub, neg_det]
  exact neg_nonneg.mpr h

section Polygon

variable {n : ℕ} [NeZero n]

def edge (P : Fin n → ℂ) (i : Fin n) : ℂ := P (i+1) - P i

@[simp] theorem gap_previous (P : Fin n → ℂ) (j : Fin n) :
    gap P (edge P) (j+1) j = 0 := by
  rw [gap,edge,← neg_sub (P (j+1)) (P j),neg_det,det_self,neg_zero]

theorem closure (P : Fin n → ℂ) : ∑ i, edge P i = 0 := by
  simp only [edge, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) P)

/-- The choice q equal to one except on the tested edge always works. -/
theorem others (P : Fin n → ℂ) (i : Fin n) :
    (∑ j, (if j = i then (0 : ℝ) else 1) • edge P j) = -edge P i := by
  have he (j : Fin n) : (if j = i then (0 : ℝ) else 1) • edge P j =
      edge P j - (if j = i then edge P j else 0) := by
    by_cases h : j = i <;> simp [h]
  simp only [he, Finset.sum_sub_distrib, closure, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, zero_sub]

end Polygon
end
end Pessimal.Tests
