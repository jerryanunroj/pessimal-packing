module

public import KernelH.Coefficients
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/- Ordinary homogeneous coefficients, including when some of the
mixed coefficients are negative. Uniqueness follows by substituting
(a,b,c) = (x,x⁸,1), which sends the monomial of index i to xⁱ. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Coeff Finset

abbrev Form := ℝ → ℝ → ℝ → ℝ

def Expansion (f : Form) (d : ℕ → ℝ) : Prop :=
  (∀ x y z, f x y z = ∑ i ∈ range 57, d i * weight i x y z) ∧
  (∀ i, 7 < i%8 + i/8 → d i = 0)

def Homogeneous (f : Form) : Prop := ∃ d, Expansion f d

def coeff (f : Form) : ℕ → ℝ := by
  classical
  exact if h : Homogeneous f then Classical.choose h else fun _ => 0

variable {f g : Form} {d e : ℕ → ℝ}

theorem Homogeneous.expansion (h : Homogeneous f) : Expansion f (coeff f) := by
  classical
  rw [coeff,dite_eq_left h]
  exact Classical.choose_spec h

private def encode (d : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ range 57, Polynomial.C (d i) * Polynomial.X^i

private theorem eval_encode (h : Expansion f d) (x : ℝ) :
    (encode d).eval x = f x (x^8) 1 := by
  rw [encode,Polynomial.eval_finsetSum,h.1]
  apply sum_congr rfl
  intro i _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    weight,one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div]

theorem Expansion.unique (h : Expansion f d) (k : Expansion f e) : d = e := by
  have he : encode d = encode e := Polynomial.funext fun x =>
    (eval_encode h x).trans (eval_encode k x).symm
  funext i
  by_cases hi : i < 57
  · have hc := congrArg (fun p : Polynomial ℝ => p.coeff i) he
    simpa only [encode,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,sum_ite_eq,
      ite_eq_left (mem_range.mpr hi)] using hc
  have ha : 7 < i%8 + i/8 := by omega
  rw [h.2 i ha,k.2 i ha]

theorem Expansion.coeff_eq (h : Expansion f d) : coeff f = d :=
  (Homogeneous.expansion (f:=f) ⟨d,h⟩).unique h

theorem Expansion.add (h : Expansion f d) (k : Expansion g e) :
    Expansion (fun x y z => f x y z + g x y z) (fun i => d i + e i) := by
  constructor
  · intro x y z
    simp only [h.1,k.1,add_mul,sum_add_distrib]
  · intro i hi
    simp only [h.2 i hi,k.2 i hi,add_zero]

theorem Expansion.scale (h : Expansion f d) (c : ℝ) :
    Expansion (fun x y z => c * f x y z) (fun i => c * d i) := by
  constructor
  · intro x y z
    simp only [h.1,mul_sum,mul_assoc]
  · intro i hi
    simp only [h.2 i hi,mul_zero]

/-- No sign condition on the entries is used. The packet mass bound
prevents carries when extracting a numerical enclosure. -/
theorem of_packet (s : Expr 7) : Homogeneous (fun x y z => s.eval x y z) ∧
    (s.pack.bound < B → ∀ j, s.pack.Near j (coeff (fun x y z => s.eval x y z) j)) := by
  obtain ⟨α,fα,q,hq,hp,hn,he,hb,hf⟩ := s.rep
  dsimp only at hf
  let k i := (q i).idx
  let a (j : ℕ) := ∑ i, if k i = j then (q i).v else 0
  have hk (i) : k i % 8 = (q i).i ∧ k i / 8 = (q i).j ∧ k i < 57 ∧ k i%8 + k i/8 ≤ 7 := by
    have h := (hq i).1
    dsimp only [k,Term.idx]
    omega
  have hm (x y z : ℝ) (i) : (q i).atPoint 7 x y z = (q i).v * weight (k i) x y z := by
    rw [Term.atPoint,weight,(hk i).1,(hk i).2.1]
    ring
  have hex : Expansion (fun x y z => s.eval x y z) a := by
    constructor
    · intro x y z
      dsimp only
      rw [hf]
      simp only [a,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_ite_eq,ite_eq_left (mem_range.mpr (hk i).2.2.1),hm]
    · intro j hj
      exact sum_eq_zero fun i _ =>
        ite_eq_right (by have := (hk i).2.2.2; intro e; rw [e] at this; omega)
  refine ⟨⟨a,hex⟩,?_⟩
  intro h j
  rw [hex.coeff_eq]
  have hmass : (∑ i, (q i).mass) < B := hb ▸ h
  have bound (w : Term → ℕ) (hw : ∀ r, w r ≤ r.mass) :
      (∑ i, w (q i)) < B := lt_of_le_of_lt (sum_le_sum fun _ _ => hw _) hmass
  have hp' := noCarry (fun i => (q i).p) k (bound Term.p (by intro r; unfold Term.mass; omega)) j
  have hn' := noCarry (fun i => (q i).n) k (bound Term.n (by intro r; unfold Term.mass; omega)) j
  have he' := noCarry (fun i => (q i).e) k (bound Term.e (by intro r; unfold Term.mass; omega)) j
  rw [Packet.Near,hp,hn,he,hp',hn',he']
  simp only [a,Nat.cast_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  split
  · exact (hq i).2
  norm_num

end
end Heptagon.ShortEdge.Sensitivity
