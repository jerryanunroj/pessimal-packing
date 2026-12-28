module
public import Certificate.Boxes

@[expose] public section

namespace Pessimal.Cert
noncomputable section

theorem parabola_upper {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (c : ℝ) :
    (2*c-x)*x ≤ (2*c-min b (max a c)) * min b (max a c) := by
  rcases le_total c a with h|h
  · rw [max_eq_left h,min_eq_right (ha.trans hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ x+a-2*c by linarith)]
  rw [max_eq_right h]
  rcases le_total c b with g|g
  · rw [min_eq_right g]
    linarith only [sq_nonneg (x-c)]
  · rw [min_eq_left g]
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*c-b-x by linarith)]

private theorem not_square {x a n : ℤ} (lo : a^2 < n) (hi : n < (a+1)^2) : x^2 ≠ n := by
  intro he
  rw [← sq_abs] at he
  by_cases h : |x| ≤ a
  · nlinarith [abs_nonneg x]
  · have h' : a+1 ≤ |x| := by omega
    nlinarith [abs_nonneg x]

/-- A zero budget cannot occur exactly at an endpoint of this grid. -/
private theorem endpoint (oct : Bool) (t : ℤ) :
    let c := (bif oct then 19 else 44)*Q
    let k := (bif oct then 1 else -3)*(625*Q*Q)
    (2*c-t)*t+k ≠ 0 := by
  intro c k he
  cases oct
  · have hn := not_square (x:=t-44*Q) (a:=32758561) (n:=61*Q^2)
      (by decide) (by decide)
    simp only [c,k,Bool.cond_false] at he
    apply hn
    linarith
  · have hn := not_square (x:=t-19*Q) (a:=131703817) (n:=986*Q^2)
      (by decide) (by decide)
    simp only [c,k,Bool.cond_true] at he
    apply hn
    linarith

theorem budget_facts {oct : Bool} {v : Params} {d : Range}
    (hd : d.Holds (Q*v.d)) :
    P * v.spare oct ≤ (budget d oct:ℝ) ∧
      (-1 < v.spare oct * (625*(Q:ℝ)*Q) → 0 < budget d oct) := by
  let c := (bif oct then 19 else 44)*Q
  let k := (bif oct then 1 else -3)*(625*Q*Q)
  let t := min (25*d.hi) (max (25*d.lo) c)
  let x := 25*Q*v.d
  have hx : (2*(c:ℝ)-x)*x ≤ (2*(c:ℝ)-t)*t := by
    dsimp only [t]
    rw [Int.cast_min,Int.cast_max,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    apply parabola_upper
    · dsimp only [x]; push_cast; linarith only [hd.1]
    · dsimp only [x]; linarith only [hd.2]
  have hb := mul_up (((2*c-t)*t+k)*P) (by decide : 0 < 625*Q*Q)
  let m := up (((2*c-t)*t+k)*P) (625*Q*Q)
  have he : (P:ℝ) * v.spare oct * (625*(Q:ℝ)*Q) = ((2*(c:ℝ)-x)*x+k)*P := by
    cases oct <;> simp only [c,k,x,Params.spare,Params.poly,Bool.cond_true,Bool.cond_false] <;>
      push_cast <;> ring
  have hn := mul_pos (mul_pos (show (0:ℝ)<625 by norm_num) q_pos) q_pos
  have hgoal : ((2*(c:ℝ)-t)*t+k)*P ≤ (m:ℝ)*(625*(Q:ℝ)*Q) := by
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat] using hb
  have hs := mul_le_mul_of_nonneg_right (add_le_add_left hx (k:ℝ)) p_pos.le
  refine ⟨(mul_le_mul_iff_left₀ hn).mp (he.trans_le (hs.trans hgoal)),?_⟩
  intro h0
  have hp := mul_lt_mul_of_pos_left h0 p_pos
  rw [← mul_assoc,he] at hp
  have hh' : (-1:ℝ) < (2*(c:ℝ)-t)*t+k := by
    apply lt_of_mul_lt_mul_left _ p_pos.le
    linarith only [hp,hs]
  have hh'' : (-1:ℤ) < (2*c-t)*t+k := by exact_mod_cast hh'
  have hh : (0:ℝ) ≤ (2*(c:ℝ)-t)*t+k := by
    exact_mod_cast (show (0:ℤ) ≤ (2*c-t)*t+k by omega)
  have hn' : (2*(c:ℝ)-t)*t+k ≠ 0 := by exact_mod_cast endpoint oct t
  have hp' := (mul_pos (lt_of_le_of_ne hh hn'.symm) p_pos).trans_le hgoal
  have hp'' := pos_of_mul_pos_left hp' hn.le
  change 0 < m
  exact_mod_cast hp''

theorem budget_upper {oct : Bool} {v : Params} {d : Range}
    (hd : d.Holds (Q*v.d)) :
    P * v.spare oct ≤ (budget d oct:ℝ) :=
  (budget_facts hd).1

theorem budget_pos {oct : Bool} {v : Params} {d : Range} (h : Feasible oct v)
    (hd : d.Holds (Q*v.d)) : 0 < budget d oct :=
  (budget_facts (v:=v) (oct:=oct) hd).2 h.spare

theorem select_interval {f : ℕ → ℝ} {x : ℝ} {n : ℕ} (hn : 0 < n) (h0 : f 0 ≤ x)
    (h1 : x ≤ f n) : ∃ j : Fin n, f j.val ≤ x ∧ x ≤ f (j.val+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (f n) x with he|he
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,he,h1⟩
    by_cases h : 0 < n
    · obtain ⟨j,hj,hj'⟩ := ih h he
      exact ⟨j.castSucc,hj,hj'⟩
    · have : n = 0 := by omega
      subst n
      exact ⟨⟨0,by decide⟩,h0,h1⟩

theorem Feasible.roots8 {v : Params} (h : Feasible true v) : (root true 0).Holds v := by
  obtain ⟨hd,ha,hb,hc,hh⟩ := h.eight rfl
  have hhi := h.upper
  have hx := h.span
  unfold Params.s at hx
  have hxy := h.order
  have hy := h.pos
  constructor <;> norm_num [root,Q,Range.Holds,ha,hb,hc,hh] <;> constructor <;> linarith

theorem Feasible.roots12 {v : Params} (h : Feasible false v) :
    ∃ j : Fin 16, (root false j.val).Holds v := by
  obtain ⟨hd,ha,hc,h1,h2⟩ := h.twelve rfl
  let f (i : ℕ) := ((root false i).d.lo : ℝ)
  have low := h.lower
  have hl : f 0 ≤ Q*v.d := by norm_num [f,root,Q]; linarith
  have hu : Q*v.d ≤ f 16 := by norm_num [f,root,Q]; linarith
  obtain ⟨j,hj,hj'⟩ := select_interval (by decide : 0<16) hl hu
  have hx := h.span
  have hxy := h.order
  have hy := h.pos
  have hb := h1.b0
  have hh := h2.b0
  unfold Params.r at hb hh
  unfold Params.s at hx
  rw [abs_le] at ha hb hc hh
  refine ⟨j,⟨⟨hj,?_⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [f,root,Bool.cond_false,Nat.cast_add,Nat.cast_one] using hj'
  all_goals
    norm_num [root,Q,Range.Holds]
    constructor <;> linarith

end
end Pessimal.Cert
