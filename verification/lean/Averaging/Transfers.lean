module

public import Averaging.Periods

@[expose] public section

/- Finite arithmetic of a periodic triangulation. The labels of both
vertices and triangles can be arbitrary finite types. Vertex incidences
and a permutation of the directed edge occurrences suffice for the
averaging argument. In a triangulation the permutation pairs the two
opposite occurrences of each edge. -/
namespace Pessimal.Averaging
noncomputable section
open Set Real
open scoped Classical

structure Data (V F : Type*) where
  vertex : F × Fin 3 → V
  angle : F × Fin 3 → ℝ
  size : F → ℝ
  transfer : F × Fin 3 → ℝ
  opposite : Equiv.Perm (F × Fin 3)

namespace Data

variable {V F : Type*} {A : ℝ} {T : Data V F}

def corrected (T : Data V F) (f : F) : ℝ := T.size f + ∑ j, T.transfer (f,j)

def paired (T : Data V F) (e : F × Fin 3) : ℝ :=
  T.transfer e + T.transfer (T.opposite e)

/-- Both inequalities in (transferplan), with no sign restriction on the
individual directed transfers. -/
structure Plan (T : Data V F) (A : ℝ) : Prop where
  face : ∀ f, A ≤ T.corrected f
  edge : ∀ e, T.paired e ≤ 0

def Tight (T : Data V F) (A : ℝ) : Prop :=
  (∀ f, T.corrected f = A) ∧ (∀ e, T.paired e = 0)

def SomeStrict (T : Data V F) (A : ℝ) : Prop :=
  (∃ f, A < T.corrected f) ∨ (∃ e, T.paired e < 0)

theorem Plan.not_tight (h : T.Plan A) : ¬T.Tight A ↔ T.SomeStrict A := by
  constructor
  · intro hn
    by_contra hs
    exact hn ⟨fun f => (eq_of_le_of_not_lt (h.face f) (fun he => hs (Or.inl ⟨f,he⟩))).symm,
      fun e => eq_of_le_of_not_lt (h.edge e) (fun he => hs (Or.inr ⟨e,he⟩))⟩
  · rintro (⟨f,hf⟩|⟨e,he⟩) ht
    · exact hf.ne (ht.1 f).symm
    · exact he.ne (ht.2 e)

variable [Fintype F]

/-- Angle data from faces and from the complete stars in one period. -/
structure Angles (T : Data V F) : Prop where
  face : ∀ f, ∑ i, T.angle (f,i) = π
  star : ∀ v, (∑ e, if T.vertex e = v then T.angle e else 0) = 2*π

def total (T : Data V F) : ℝ := ∑ f, T.size f

/-- Every transfer appears twice in the sum of the edge-pair totals. -/
theorem pair_sum (T : Data V F) :
    ∑ e, T.paired e = 2 * ∑ e, T.transfer e := by
  simp only [paired,Finset.sum_add_distrib,Equiv.sum_comp T.opposite T.transfer,two_mul]

theorem face_sum (T : Data V F) :
    ∑ f, T.corrected f = T.total + ∑ e, T.transfer e := by
  rw [Fintype.sum_prod_type T.transfer]
  simp only [corrected,total,Finset.sum_add_distrib]

variable [Fintype V]

/-- Summing the same corner angles in two orders gives exactly 2N faces. -/
theorem Angles.card (h : T.Angles) : Fintype.card F = 2 * Fintype.card V := by
  have he : (Fintype.card F : ℝ) * π = (Fintype.card V : ℝ) * (2*π) := by
    calc
      _ = ∑ _ : F, π := by simp
      _ = ∑ f, ∑ i, T.angle (f,i) := Finset.sum_congr rfl (fun f _ => (h.face f).symm)
      _ = ∑ e, T.angle e := (Fintype.sum_prod_type T.angle).symm
      _ = ∑ v : V, ∑ e, if T.vertex e = v then T.angle e else 0 := by
        rw [Finset.sum_comm]
        simp
      _ = ∑ _ : V, 2*π := Finset.sum_congr rfl (fun v _ => h.star v)
      _ = _ := by simp
  apply (Nat.cast_inj (R := ℝ)).mp
  push_cast
  apply mul_right_cancel₀ pi_pos.ne'
  linarith only [he]

/-- Exact gain identity. The paired deficits are summed over occurrences,
hence the factor one half in the edge term. -/
theorem Angles.gain (h : T.Angles) (A : ℝ) :
    T.total - Fintype.card V * (2*A) =
      (∑ f, (T.corrected f - A)) + (∑ e, -T.paired e) / 2 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_neg_distrib,pair_sum,face_sum,h.card]
  push_cast
  ring

theorem Plan.lower (h : T.Plan A) (ha : T.Angles) :
    Fintype.card V * (2*A) ≤ T.total := by
  rw [← sub_nonneg,ha.gain A]
  exact add_nonneg (Finset.sum_nonneg (fun f _ => sub_nonneg.mpr (h.face f)))
    (div_nonneg (Finset.sum_nonneg (fun e _ => neg_nonneg.mpr (h.edge e))) two_pos.le)

theorem Plan.equality (h : T.Plan A) (ha : T.Angles) :
    T.total = Fintype.card V * (2*A) ↔ T.Tight A := by
  rw [← sub_eq_zero,ha.gain A]
  have ha' (f : F) (_ : f ∈ Finset.univ) : 0 ≤ T.corrected f - A :=
    sub_nonneg.mpr (h.face f)
  have hb' (e : F × Fin 3) (_ : e ∈ Finset.univ) : 0 ≤ -T.paired e :=
    neg_nonneg.mpr (h.edge e)
  have hf := Finset.sum_nonneg ha'
  have he := Finset.sum_nonneg hb'
  constructor
  · intro hz
    have hx : ∑ f, (T.corrected f - A) = 0 := by linarith only [hf,he,hz]
    have hy : ∑ e, -T.paired e = 0 := by linarith only [hf,he,hz]
    exact ⟨fun f => sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg ha').mp hx f
      (Finset.mem_univ _)),fun e => neg_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hb').mp hy e (Finset.mem_univ _))⟩
  · intro ht
    simp [ht.1,ht.2]

theorem Plan.strict (h : T.Plan A) (ha : T.Angles) :
    Fintype.card V * (2*A) < T.total ↔ T.SomeStrict A := by
  rw [lt_iff_le_and_ne,and_iff_right (h.lower ha),ne_eq,eq_comm,h.equality ha,h.not_tight]

variable {K : Set ℂ} {S : Set (Set ℂ)} {a b : ℂ}

/-- The precise numerical inputs needed from the triangulation of one
period. In particular the area partition is a hypothesis. -/
structure Matches (T : Data V F) (S : Set (Set ℂ)) (a b : ℂ) : Prop extends T.Angles where
  centers : Fintype.card V = count S a b
  partition : T.total = |det a b|

theorem Plan.density_le (h : T.Plan A) (hm : T.Matches S a b) (hA : 0 < A)
    (hK : Body K) (hs : Family K S) (hp : Periods S a b) (c : ℝ → ℂ) :
    densityOf S c ≤ area K / (2*A) := by
  have hl := h.lower hm.toAngles
  rw [hm.centers,hm.partition] at hl
  rw [hp.density hK hs,div_le_div_iff₀ (abs_pos.mpr hp.indep) (mul_pos two_pos hA)]
  linarith only [mul_le_mul_of_nonneg_left hl (area_pos hK).le]

theorem Plan.density_eq (h : T.Plan A) (hm : T.Matches S a b) (hA : 0 < A)
    (hK : Body K) (hs : Family K S) (hp : Periods S a b) (c : ℝ → ℂ) :
    densityOf S c = area K / (2*A) ↔ T.Tight A := by
  rw [← h.equality hm.toAngles,hm.centers,hm.partition,hp.density hK hs,
    div_eq_div_iff (abs_pos.mpr hp.indep).ne' (mul_pos two_pos hA).ne']
  rw [show (count S a b : ℝ) * area K * (2*A) = area K * (count S a b * (2*A)) by ring,
    mul_right_inj' (area_pos hK).ne',eq_comm]

theorem Plan.density_lt (h : T.Plan A) (hm : T.Matches S a b) (hA : 0 < A)
    (hK : Body K) (hs : Family K S) (hp : Periods S a b) (c : ℝ → ℂ) :
    densityOf S c < area K / (2*A) ↔ T.SomeStrict A := by
  rw [lt_iff_le_and_ne,and_iff_right (h.density_le hm hA hK hs hp c),ne_eq,
    h.density_eq hm hA hK hs hp c,h.not_tight]

end Data
end
end Pessimal.Averaging
