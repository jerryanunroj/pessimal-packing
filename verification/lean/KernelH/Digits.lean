module

public import KernelH.Expansion

@[expose] public section

namespace Heptagon.Coeff
noncomputable section
open Finset

section NoCarry
variable {α : Type} [Fintype α] (f k : α → ℕ)

/-- If the sum of the (unpacked) coefficients is below B then extracting
    digit j recovers the exact sum over terms with exponent j. -/
theorem noCarry (h : ∑ i, f i < B) (j : ℕ) :
    Packet.digit (∑ i, f i * B^(k i)) j = ∑ i, if k i = j then f i else 0 := by
  let low (i : α) := if k i < j then f i * B^(k i) else 0
  let mid (i : α) := if k i = j then f i else 0
  let high (i : α) := if j < k i then f i * B^(k i - (j+1)) else 0
  have pos : 0 < B := by unfold B; positivity
  have hlo : (∑ i, low i) < B^j := by
    cases j with
    | zero => simp [low]
    | succ j =>
      have hs : (∑ i, low i) ≤ (∑ i, f i)*B^j := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        dsimp only [low]
        split
        next h =>
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
        exact Nat.zero_le _
      rw [pow_succ']
      exact hs.trans_lt (Nat.mul_lt_mul_of_pos_right h (pow_pos pos _))
  have hm : (∑ i, mid i) < B := by
    apply lt_of_le_of_lt _ h
    apply sum_le_sum
    intro i _
    dsimp only [mid]
    split <;> omega
  have hs : (∑ i, f i * B^(k i)) =
      (∑ i, low i) + ((∑ i, mid i)+(∑ i, high i)*B)*B^j := by
    simp only [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (k i) j with lt|eq|gt
    · simp [low,mid,high,lt,lt.ne,lt.not_gt]
    · simp [low,mid,high,eq]
    · simp only [low,mid,high,ite_eq_right gt.not_gt,ite_eq_right gt.ne',ite_eq_left gt,zero_add]
      rw [mul_assoc,mul_assoc,← pow_succ',← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hs,Packet.digit,Nat.add_mul_div_right _ _ (pow_pos pos _),Nat.div_eq_of_lt hlo,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hm]
end NoCarry

namespace Packet
private theorem all_at {s : Packet} {n : ℕ} (h : s.all n = true) {i : ℕ}
    (hi : i < n) (h₀ : i ≠ 0) (h₇ : i ≠ 7) (h₅₆ : i ≠ 56) (hv : i%8 + i/8 ≤ 7) :
    s.strict i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · subst n
      simpa [h₀,h₇,h₅₆,hv,not_lt.mpr hv] using h.1
    exact ih h.2 lt
/-- Rigorous enclosure of one ordinary coefficient of the polynomial. -/
def Near (s : Packet) (i : ℕ) (x : ℝ) :=
  |x*(scale:ℝ)^s.w - (digit s.p i:ℝ) + (digit s.n i:ℝ)| ≤ digit s.e i

theorem Near.pos {s : Packet} {i : ℕ} {x : ℝ} (h : s.Near i x) (hs : s.strict i = true) :
    0 < x := by
  rw [strict,decide_eq_true_eq] at hs
  have lower := (Nat.cast_lt (α:=ℝ)).mpr hs
  rw [Nat.cast_add] at lower
  have sp : 0 < (scale:ℝ) := by unfold scale; positivity
  exact pos_of_mul_pos_left (by linarith [(abs_le.mp h).1] : 0 < x*(scale:ℝ)^s.w) (by positivity)

end Packet

def weight (k : ℕ) (x y z : ℝ) :=
  x^(k%8) * y^(k/8) * z^(7-(k%8+k/8))

private theorem weight_nonneg (k : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ weight k x y z := by unfold weight; positivity

private theorem weight_a {k : ℕ} :
    weight k 1 0 0 = if k = 7 then 1 else 0 := by
  unfold weight
  split
  next eq => norm_num [eq]
  next ne =>
    rcases (show k/8 ≠ 0 ∨ 7-(k%8+k/8) ≠ 0 by omega) with h|h <;> simp [zero_pow h]

private theorem weight_b {k : ℕ} (hk : k < 57) :
    weight k 0 1 0 = if k = 56 then 1 else 0 := by
  unfold weight
  split
  next eq => norm_num [eq]
  next ne =>
    rcases (show k%8 ≠ 0 ∨ 7-(k%8+k/8) ≠ 0 by omega) with h|h <;> simp [zero_pow h]

private theorem weight_c {k : ℕ} :
    weight k 0 0 1 = if k = 0 then 1 else 0 := by
  unfold weight
  split
  next eq => norm_num [eq]
  next ne =>
    rcases (show k%8 ≠ 0 ∨ k/8 ≠ 0 by omega) with h|h <;> simp [zero_pow h]

/-- Positive digits give strict inequalities for the corresponding real
    coefficients. Pure powers are identified directly by their corner values. -/
theorem decompose (s : Expr 7) (h : s.pack.check = true) :
    ∃ a : ℕ → ℝ,
      (∀ x y z, s.eval x y z = ∑ i ∈ range 57, a i * weight i x y z) ∧
      (∀ i, s.pack.Near i (a i)) ∧
      (∀ i, 7 < i%8+i/8 → a i = 0) ∧
      s.eval 1 0 0 = a 7 ∧ s.eval 0 1 0 = a 56 ∧ s.eval 0 0 1 = a 0 := by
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
  refine ⟨a,?_,?_,?_,?_,?_,?_⟩
  · intro x y z
    rw [hf]
    simp only [a,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (hk i).2.2.1),hm]
  · intro j
    have hmass : (∑ i, (q i).mass) < B := by
      rw [← hb]
      rw [Packet.check,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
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
  · intro j hj
    exact sum_eq_zero fun i _ => ite_eq_right (by have := (hk i).2.2.2; intro e; rw [e] at this; omega)
  · rw [hf]
    apply sum_congr rfl
    intro i _
    rw [hm,weight_a,mul_ite,mul_one,mul_zero]
  · rw [hf]
    apply sum_congr rfl
    intro i _
    rw [hm,weight_b (hk i).2.2.1,mul_ite,mul_one,mul_zero]
  · rw [hf]
    apply sum_congr rfl
    intro i _
    rw [hm,weight_c,mul_ite,mul_one,mul_zero]

/-- The mixed-coefficient certificate proves positivity off the vertices.
    A vertex whose digit fails the strict test is settled by exact algebra. -/
theorem Expr.nonneg (s : Expr 7) (h : s.pack.check = true)
    (ha : s.pack.strict 7 ≠ true → s.eval 1 0 0 = 0)
    (hb : s.pack.strict 56 ≠ true → s.eval 0 1 0 = 0)
    (hc : s.pack.strict 0 ≠ true → s.eval 0 0 1 = 0)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z = 1) :
    0 ≤ s.eval x y z ∧ (s.eval x y z ≤ 0 →
       (x=1 ∧ y=0 ∧ z=0 ∧ s.pack.strict 7 ≠ true) ∨
       (x=0 ∧ y=1 ∧ z=0 ∧ s.pack.strict 56 ≠ true) ∨
       (x=0 ∧ y=0 ∧ z=1 ∧ s.pack.strict 0 ≠ true)) := by
  obtain ⟨a,he,ha',h0,ea,eb,ec⟩ := decompose s h
  have hp (i) := (ha' i).pos
  rw [Packet.check,Bool.and_eq_true] at h
  have hpos (i : ℕ) (hi : i < 57) (h₀ : i ≠ 0) (h₇ : i ≠ 7) (h₅₆ : i ≠ 56)
      (hv : i%8 + i/8 ≤ 7) : 0 < a i :=
    hp i (Packet.all_at h.2 hi h₀ h₇ h₅₆ hv)
  have hn (i : ℕ) (hi : i ∈ range 57) : 0 ≤ a i * weight i x y z := by
    refine mul_nonneg ?_ (weight_nonneg i hx hy hz)
    by_cases ht : s.pack.strict i = true
    · exact (hp i ht).le
    rcases eq_or_ne i 7 with rfl|e₇
    · exact (ea.symm.trans (ha ht)).ge
    rcases eq_or_ne i 56 with rfl|e₅₆
    · exact (eb.symm.trans (hb ht)).ge
    rcases eq_or_ne i 0 with rfl|e₀
    · exact (ec.symm.trans (hc ht)).ge
    rcases le_or_gt (i%8+i/8) 7 with hv|hv
    · exact (hpos i (mem_range.mp hi) e₀ e₇ e₅₆ hv).le
    exact (h0 i hv).ge
  constructor
  · rw [he]
    exact sum_nonneg hn
  intro le
  have bad (i : ℕ) (hi : i < 57) (hp : 0 < a i) (hw : 0 < weight i x y z) : False := by
    have hle := single_le_sum hn (mem_range.mpr hi)
    rw [← he] at hle
    exact (hle.trans le).not_gt (mul_pos hp hw)
  rcases hx.eq_or_lt with x0|xp
  · rcases hy.eq_or_lt with y0|yp
    · have z1 : z = 1 := by linarith
      refine Or.inr (Or.inr ⟨x0.symm,y0.symm,z1,?_⟩)
      rw [← x0,← y0,z1,ec] at le
      exact fun ht => le.not_gt (hp _ ht)
    rcases hz.eq_or_lt with z0|zp
    · have y1 : y = 1 := by linarith
      refine Or.inr (Or.inl ⟨x0.symm,y1,z0.symm,?_⟩)
      rw [← x0,y1,← z0,eb] at le
      exact fun ht => le.not_gt (hp _ ht)
    exact (bad 8 (by decide) (hpos 8 (by decide) (by decide) (by decide) (by decide)
      (by decide)) (by norm_num [weight]; positivity)).elim
  rcases hy.eq_or_lt with y0|yp
  · rcases hz.eq_or_lt with z0|zp
    · have x1 : x = 1 := by linarith
      refine Or.inl ⟨x1,y0.symm,z0.symm,?_⟩
      rw [x1,← y0,← z0,ea] at le
      exact fun ht => le.not_gt (hp _ ht)
    exact (bad 1 (by decide) (hpos 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)) (by norm_num [weight]; positivity)).elim
  exact (bad 14 (by decide) (hpos 14 (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by norm_num [weight]; positivity)).elim

end
end Heptagon.Coeff
