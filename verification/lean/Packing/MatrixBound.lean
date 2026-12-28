module

public import Packing.Jet
import Mathlib.Tactic.FinCases

@[expose] public section

/- The elementary quadratic bound used on the eight-variable expansion. -/
namespace Pessimal.Near.Basis7
noncomputable section
open Filter Topology

def all8 (p : Idx → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

theorem all8_ok {p : Idx → Bool} (h : all8 p = true) (i : Idx) : p i = true := by
  simp only [all8,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def Jet.testPair (a : Jet) (i j : Idx) : Bool :=
  let z := a.mat i j + a.mat j i
  if i = j then (z - Cub.ofInt 4000000).pos
  else (z + Cub.ofInt 400000).pos && (Cub.ofInt 400000 - z).pos

def Jet.test (a : Jet) : Bool :=
  a.val.zeroTest && all8 (fun i => (a.grad i).zeroTest && all8 (a.testPair i))

def Strong (q : Mat) : Prop :=
  ∀ i j, if i = j then (4000000:ℝ) < q i j + q j i
    else -(400000:ℝ) < q i j + q j i ∧ q i j + q j i < 400000

theorem Jet.test_ok {a : Jet} (h : a.test = true) :
    a.val.val = 0 ∧ a.linear = 0 ∧ Strong (fun i j => (a.mat i j).val) := by
  obtain ⟨hz,hb⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Cub.zero_ok hz,?_,?_⟩
  · funext i
    exact Cub.zero_ok (Bool.and_eq_true_iff.mp (all8_ok hb i)).1
  intro i j
  have hv := all8_ok (Bool.and_eq_true_iff.mp (all8_ok hb i)).2 j
  dsimp only [testPair] at hv
  by_cases he : i = j
  · rw [ite_eq_left he] at hv ⊢
    simpa [sub_pos] using Cub.pos_ok hv
  · rw [ite_eq_right he] at hv ⊢
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
    have h1' := Cub.pos_ok h1
    have h2' := Cub.pos_ok h2
    norm_num at h1' h2'
    constructor <;> linarith

theorem Strong.near {q : V → Mat} (h : Strong (q 0))
    (hc : ∀ i j, Continuous (fun x => q x i j)) :
    ∀ᶠ x in 𝓝 (0:V), Strong (q x) := by
  unfold Strong
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have h0 := h i j
  have ht := ((hc i j).add (hc j i)).tendsto 0
  by_cases he : i = j
  · simp only [ite_eq_left he] at h0 ⊢
    exact ht.eventually_const_lt h0
  · simp only [ite_eq_right he] at h0 ⊢
    exact (ht.eventually_const_lt h0.1).and (ht.eventually_lt_const h0.2)

private theorem lower_pair {q : Mat} (h : Strong q) (x : V) (i j : Idx) :
    (if i = j then 4000000*(x i)^2 else 0) - 200000*((x i)^2+(x j)^2) ≤
      x i*x j*(q i j + q j i) := by
  have hp := h i j
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl] at hp ⊢
    linarith only [sq_nonneg (x i),mul_le_mul_of_nonneg_left hp.le (sq_nonneg (x i))]
  · rw [ite_eq_right he] at hp ⊢
    rcases le_total 0 (x i*x j) with ht|ht
    · linarith only [sq_nonneg (x i-x j),mul_le_mul_of_nonneg_left hp.1.le ht]
    · linarith only [sq_nonneg (x i+x j),mul_le_mul_of_nonpos_left hp.2.le ht]

theorem Strong.lower {q : Mat} (h : Strong q) (x : V) :
    400000*(∑ i, (x i)^2) ≤ second q x := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => lower_pair h x i j
  have he : ∑ i, ∑ j, x i*x j*(q i j + q j i) = 2 * second q x := by
    simp only [mul_add,Finset.sum_add_distrib,second,two_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hs
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Idx,Nat.cast_ofNat] at hs
  linarith only [hs]


theorem Expr.local_bound (p : Expr) (ht : p.j.test = true) :
    ∀ᶠ x in 𝓝 (0:V), 0 ≤ p.f x ∧ (p.f x = 0 → x = 0) := by
  obtain ⟨hv,hg,hs⟩ := Jet.test_ok ht
  obtain ⟨_,q,hq,hq0,he⟩ := p.ok
  have h0 : Strong (q 0) := by
    rw [show q 0 = fun i j => (p.j.mat i j).val from funext fun i => funext (hq0 i)]
    exact hs
  filter_upwards [h0.near hq] with x hx
  have hle : 400000 * (∑ i, (x i)^2) ≤ p.f x := by
    rw [he,hv,hg,show first 0 x = 0 by simp [first],zero_add,zero_add]
    exact hx.lower x
  have hsum : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(mul_nonneg (by norm_num) hsum).trans hle,?_⟩
  intro hz
  have heq : ∑ i, (x i)^2 = 0 := by linarith only [hle,hsum,hz]
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp heq i (Finset.mem_univ i))

end
end Pessimal.Near.Basis7

