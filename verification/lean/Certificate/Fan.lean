module
public import Certificate.Cones

@[expose] public section

namespace Pessimal.Cert
noncomputable section

def sign (i : Bool) : ℝ := bif i then 1 else -1

theorem Range.Holds.orient {x : Range} {a : ℝ} (hx : x.Holds a) (i : Bool) :
    (x.orient i).Holds (sign i * a) := by
  cases i
  · simpa only [Range.orient,sign,Bool.cond_false,neg_one_mul] using hx.neg
  · simpa only [Range.orient,sign,Bool.cond_true,one_mul] using hx

theorem allowance {A : ℤ} {a l α : ℝ}
    (ha : l ≤ a) (hp : 0 ≤ α) (hA : (P:ℝ)*α ≤ A) :
    -(P:ℝ)*α*a ≤ max 0 (-(A:ℝ)*l) := by
  have h := mul_nonneg p_pos.le hp
  by_cases h0 : 0 ≤ a
  · exact le_trans (by rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (mul_nonneg h h0)) (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have h' := mul_le_mul hA (neg_le_neg ha) (neg_nonneg.mpr (le_of_not_ge h0)) (h.trans hA)
  linarith

theorem axis_good {X A B C : Range} {x a b c : ℝ} {l m r : ℤ} {α β γ : ℝ}
    (hx : X.Holds x) (ha : A.Holds a) (hb : B.Holds b) (hc : C.Holds c)
    (ep : x = α*a + β*b + γ*c) (off : α = 0 ∨ γ = 0)
    (pa : 0 ≤ α) (pb : 0 ≤ β) (pc : 0 ≤ γ)
    (ll : P*α ≤ (l:ℝ)) (mm : P*β ≤ (m:ℝ)) (rr : P*γ ≤ (r:ℝ)) :
    P*β ≤ (axisBound X A B C l r m : ℝ) := by
  let i := decide (0 < B.lo)
  let d := (B.orient i).lo
  let w := max 0 (max (-l * (A.orient i).lo) (-r * (C.orient i).lo))
  by_cases hd : 0 < d
  · change P*β ≤ (↑(if 0 < d then min m (up (P*(X.orient i).hi+w) d) else m) : ℝ)
    rw [ite_eq_left hd,Int.cast_min]
    refine le_min mm ?_
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    apply (mul_le_mul_iff_left₀ hd').mp
    apply le_trans _ (mul_up _ hd)
    rw [Int.cast_add,Int.cast_mul]
    have hw : -(P:ℝ)*α*(sign i*a) - P*γ*(sign i*c) ≤ (w:ℝ) := by
      dsimp only [w]
      rw [Int.cast_max,Int.cast_max,Int.cast_zero,Int.cast_mul,Int.cast_mul,Int.cast_neg,Int.cast_neg]
      rcases off with e|e
      · rw [e,mul_zero,zero_mul,zero_sub,← neg_mul,← neg_mul]
        exact (allowance (hc.orient i).1 pc rr).trans (max_le_max le_rfl (le_max_right _ _))
      · rw [e,mul_zero,zero_mul,sub_zero]
        exact (allowance (ha.orient i).1 pa ll).trans (max_le_max le_rfl (le_max_left _ _))
    have h1 := mul_le_mul_of_nonneg_left (hb.orient i).1 (mul_nonneg p_pos.le pb)
    have h2 := mul_le_mul_of_nonneg_left (hx.orient i).2 p_pos.le
    rw [ep] at h2
    dsimp only [d]
    linarith
  · change P*β ≤ (↑(if 0 < d then min m (up (P*(X.orient i).hi+w) d) else m) : ℝ)
    rw [ite_eq_right hd]
    exact mm

theorem center_good {X A B C : Vec} {x a b c : ℂ} {z : Dev} (hz : Cube z)
    (hx : X.Has z x) (ha : A.Has z a) (hb : B.Has z b) (hc : C.Has z c)
    {l m r : ℤ} {α β γ : ℝ}
    (ep : x = α • a + β • b + γ • c) (off : α = 0 ∨ γ = 0)
    (pa : 0 ≤ α) (pb : 0 ≤ β) (pc : 0 ≤ γ)
    (ll : P*α ≤ (l:ℝ)) (mm : P*β ≤ (m:ℝ)) (rr : P*γ ≤ (r:ℝ)) :
    P*β ≤ (centerBound X A B C l r m : ℝ) := by
  have h1 := congrArg Complex.re ep
  have h2 := congrArg Complex.im ep
  simp only [Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im,smul_eq_mul] at h1 h2
  have h3 := axis_good (X:=X.x.range) (A:=A.x.range) (B:=B.x.range) (C:=C.x.range)
    (hx.x.range hz) (ha.x.range hz) (hb.x.range hz) (hc.x.range hz) h1 off pa pb pc ll mm rr
  exact axis_good (X:=X.y.range) (A:=A.y.range) (B:=B.y.range) (C:=C.y.range)
    (hx.y.range hz) (ha.y.range hz) (hb.y.range hz) (hc.y.range hz) h2 off pa pb pc ll h3 rr

theorem ratio_upper {p q : ℤ} {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ p)
    (hq : 0 < q) (hl : (q:ℝ) ≤ y) :
    P * (x/y) ≤ (up (P*p) q : ℝ) := by
  have hy : 0 < y := lt_of_lt_of_le (by exact_mod_cast hq) hl
  rw [← mul_div_assoc,div_le_iff₀ hy]
  apply up_ge (mul_nonneg p_pos.le hx) _ hq hl
  rw [Int.cast_mul]
  exact mul_le_mul_of_nonneg_left hu p_pos.le


theorem fan_ok {X A B C : Vec} {x a b c : ℂ} {z : Dev} (hz : Cube z)
    (hx : X.Has z x) (ha : A.Has z a) (hb : B.Has z b) (hc : C.Has z c)
    (h : (fan X A B C).ok = true) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ (α = 0 ∨ γ = 0) ∧
      x = α • a + β • b + γ • c ∧
      P * α ≤ ((fan X A B C).left : ℝ) ∧ P * β ≤ ((fan X A B C).mid : ℝ) ∧
      P * γ ≤ ((fan X A B C).right : ℝ) := by
  open Form in
    simp only [fan,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hr⟩,he⟩,hf⟩ := h
  have hL := (Form.of_cross ha hb hz).lower hz
  have hR := (Form.of_cross hb hc hz).lower hz
  have hA := (Form.of_cross ha hx hz)
  have hC := (Form.of_cross hx hc hz)
  have hS := (Form.of_cross hx hb hz)
  have e0 : 0 ≤ det a x := le_trans (by exact_mod_cast he) (hA.lower hz)
  have f0 : 0 ≤ det x c := le_trans (by exact_mod_cast hf) (hC.lower hz)
  have l0 : 0 < det a b := lt_of_lt_of_le (by exact_mod_cast hl) hL
  have r0 : 0 < det b c := lt_of_lt_of_le (by exact_mod_cast hr) hR
  let u := Form.cross X B
  let L := up (P * max 0 u.hi) (Form.cross A B).lo
  let R := up (P * max 0 (-u.lo)) (Form.cross B C).lo
  let M := max (up (P * (Form.cross A X).hi) (Form.cross A B).lo)
    (up (P * (Form.cross X C).hi) (Form.cross B C).lo)
  have lp : P * (0:ℝ) ≤ (L:ℝ) := by
    rw [mul_zero]
    exact up_nonneg (by rw [Int.cast_mul]; exact mul_nonneg p_pos.le (by simp)) hl
  have rp : P * (0:ℝ) ≤ (R:ℝ) := by
    rw [mul_zero]
    exact up_nonneg (by rw [Int.cast_mul]; exact mul_nonneg p_pos.le (by simp)) hr
  rcases le_total 0 (det x b) with h1|h1
  · let α := det x b / det a b
    let β := det a x / det a b
    have pa : 0 ≤ α := div_nonneg h1 l0.le
    have pb : 0 ≤ β := div_nonneg e0 l0.le
    have lr : P * α ≤ (L:ℝ) := ratio_upper h1
      (by rw [Int.cast_max]; exact le_max_of_le_right (hS.upper hz)) hl hL
    have mr : P * β ≤ (M:ℝ) := by
      dsimp only [M]; rw [Int.cast_max]
      exact le_max_of_le_left (ratio_upper e0 (hA.upper hz) hl hL)
    have eq : x = α • a + β • b + (0:ℝ) • c := by
      rw [zero_smul,add_zero]
      exact decompose l0.ne' x
    have ho : α = 0 ∨ (0:ℝ) = 0 := Or.inr rfl
    exact ⟨α,β,0,pa,pb,le_rfl,ho,eq,lr,
      center_good hz hx ha hb hc eq ho pa pb le_rfl lr mr rp, rp⟩
  · let β := det x c / det b c
    let γ := det b x / det b c
    have hh : 0 ≤ det b x := by rw [det_swap]; exact neg_nonneg.mpr h1
    have pb : 0 ≤ β := div_nonneg f0 r0.le
    have pc : 0 ≤ γ := div_nonneg hh r0.le
    have rr : P * γ ≤ (R:ℝ) := ratio_upper hh
      (by rw [Int.cast_max,Int.cast_neg,det_swap b x]
          exact le_max_of_le_right (neg_le_neg (hS.lower hz))) hr hR
    have mr : P * β ≤ (M:ℝ) := by
      dsimp only [M]
      rw [Int.cast_max]
      exact le_max_of_le_right (ratio_upper f0 (hC.upper hz) hr hR)
    have eq : x = (0:ℝ) • a + β • b + γ • c := by
      rw [zero_smul,zero_add]
      exact decompose r0.ne' x
    have ho : (0:ℝ) = 0 ∨ γ = 0 := Or.inl rfl
    exact ⟨0,β,γ,le_rfl,pb,pc,ho,eq,lp,
      center_good hz hx ha hb hc eq ho le_rfl pb pc lp mr rr, rr⟩

end
end Pessimal.Cert
