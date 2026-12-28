module
public import Certificate.Weighted

@[expose] public section

namespace Pessimal.Cert
noncomputable section

theorem half_q : (↑(Q / 2 : ℤ):ℝ) = (Q:ℝ)/2 := by norm_num [Q]

namespace Range

variable {r : Range} {x : ℝ}

theorem Holds.trimHi (hr : r.Holds x) {h : ℤ} (hh : x ≤ (h:ℝ)) :
    (r.trimHi h).Holds x := by
  exact ⟨hr.1,by dsimp only [Range.trimHi]; rw [Int.cast_min]; exact le_min hr.2 hh⟩

theorem Holds.trimLo (hr : r.Holds x) {l : ℤ} (hl : (l:ℝ) ≤ x) :
    (r.trimLo l).Holds x := by
  exact ⟨by dsimp only [Range.trimLo]; rw [Int.cast_max]; exact max_le hr.1 hl,hr.2⟩

theorem Holds.clip (hr : r.Holds x) {l h : ℤ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) :
    (r.clip l h).Holds x := (hr.trimLo hl).trimHi hh

theorem Holds.nonempty (hr : r.Holds x) : r.empty = false := by
  simp only [empty,decide_eq_false_iff_not,not_lt]
  exact hr.ordered

theorem Holds.split (hr : r.Holds x) : ∃ l, (r.half l).Holds x := by
  rcases le_total x (((r.lo+r.hi).tdiv 2):ℝ) with h|h
  · exact ⟨true,hr.1,h⟩
  · exact ⟨false,h,hr.2⟩

end Range

/-- Four nonnegative factors in the turn inequality, with `k` the
    half-length used in these coordinates. -/
structure Turn (k s r x y a b : ℝ) : Prop where
  x0 : 0 ≤ s+x
  b0 : 0 ≤ r+b
  a0 : 0 ≤ k+a
  y0 : 0 ≤ s+y
  le : (s+x)*(r+b) ≤ (k+a)*(s+y)

structure Corners (s r x y a b : ℝ) : Prop where
  b0 : |b| ≤ r
  turns : ∀ i j, Turn (1/2) s r (sign i*x) (sign j*y) (sign i*a) (sign j*b)

theorem Turn.scale {s r x y a b : ℝ} (h : Turn (1/2) s r x y a b) :
    Turn ((Q:ℝ)/2) (Q*s) (Q*r) (Q*x) (Q*y) (Q*a) (Q*b) := by
  have qs := q_pos.le
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [mul_add] using mul_nonneg qs h.x0
  · simpa only [mul_add] using mul_nonneg qs h.b0
  · linarith only [mul_nonneg qs h.a0]
  · simpa only [mul_add] using mul_nonneg qs h.y0
  · linarith only [mul_le_mul_of_nonneg_left h.le (sq_nonneg (Q:ℝ))]

namespace Side

structure Holds (p : Side) (x y a b : ℝ) : Prop where
  x : p.x.Holds x
  y : p.y.Holds y
  a : p.a.Holds a
  b : p.b.Holds b

variable {p : Side} {x y a b s r : ℝ} {S R : Range}

theorem Holds.orient (hp : p.Holds x y a b) (i j : Bool) :
    (p.orient i j).Holds (sign i*x) (sign j*y) (sign i*a) (sign j*b) :=
  ⟨hp.x.orient i,hp.y.orient j,hp.a.orient i,hp.b.orient j⟩

theorem Holds.cut (hp : p.Holds x y a b) (hs : S.Holds s) (hr : R.Holds r)
    (ineq : Turn ((Q:ℝ)/2) s r x y a b) :
    (p.cut S R).Holds x y a b := by
  let A := max 0 (S.lo+p.x.lo)
  let B := max 0 (R.lo+p.b.lo)
  let C := Q/2+p.a.hi
  let D := S.hi+p.y.hi
  let l := A*B
  let h := C*D
  have a0 : (0:ℝ) ≤ A := by simp [A]
  have b0 : (0:ℝ) ≤ B := by simp [B]
  have al : (A:ℝ) ≤ s+x := by
    dsimp only [A]; rw [Int.cast_max,Int.cast_zero,Int.cast_add]
    exact max_le ineq.x0 (add_le_add hs.1 hp.x.1)
  have bl : (B:ℝ) ≤ r+b := by
    dsimp only [B]; rw [Int.cast_max,Int.cast_zero,Int.cast_add]
    exact max_le ineq.b0 (add_le_add hr.1 hp.b.1)
  have ch : (Q:ℝ)/2+a ≤ C := by
    dsimp only [C]; rw [Int.cast_add,half_q]; exact add_le_add le_rfl hp.a.2
  have dh : s+y ≤ D := by
    dsimp only [D]; rw [Int.cast_add]; exact add_le_add hs.2 hp.y.2
  have c0 := ineq.a0.trans ch
  have d0 := ineq.y0.trans dh
  have lo : (l:ℝ) ≤ (s+x)*(r+b) := by
    dsimp only [l]; rw [Int.cast_mul]; exact mul_le_mul al bl b0 ineq.x0
  have hi : ((Q:ℝ)/2+a)*(s+y) ≤ h := by
    dsimp only [h]; rw [Int.cast_mul]; exact mul_le_mul ch dh ineq.y0 c0
  have e : ¬(C < 0 ∨ D < 0 ∨ h < l) := by
    have h1 : 0 ≤ C := by exact_mod_cast c0
    have h2 : 0 ≤ D := by exact_mod_cast d0
    have h3 : l ≤ h := by exact_mod_cast lo.trans (ineq.le.trans hi)
    omega
  dsimp only [Side.cut]
  constructor <;> dsimp only
  · rw [ite_eq_right e]
    split
    · rename_i hb
      apply hp.x.trimHi
      rw [Int.cast_sub]
      apply le_sub_iff_add_le.mpr
      apply (mul_le_mul_iff_left₀ (show 0 < (B:ℝ) by exact_mod_cast hb)).mp
      apply le_trans _ (mul_up _ hb)
      apply le_trans _ (ineq.le.trans hi)
      exact mul_le_mul ((add_le_add le_rfl hs.1).trans_eq (add_comm x _)) bl b0 ineq.x0
    · exact hp.x
  · split
    · rename_i hc
      apply hp.y.trimLo
      rw [Int.cast_sub]
      apply sub_le_iff_le_add.mpr
      apply (mul_le_mul_iff_left₀ (show 0 < (C:ℝ) by exact_mod_cast hc)).mp
      refine le_trans (div_mul _ hc) ((lo.trans ineq.le).trans ?_)
      rw [mul_comm (y+_)]
      exact mul_le_mul ch ((add_comm _ _).le.trans (add_le_add le_rfl hs.2)) ineq.y0 c0
    · exact hp.y
  · split
    · rename_i hd
      apply hp.a.trimLo
      rw [Int.cast_sub,half_q]
      apply sub_le_iff_le_add.mpr
      apply (mul_le_mul_iff_left₀ (show 0 < (D:ℝ) by exact_mod_cast hd)).mp
      refine le_trans (div_mul _ hd) ((lo.trans ineq.le).trans ?_)
      rw [add_comm a]
      exact mul_le_mul_of_nonneg_left dh ineq.a0
    · exact hp.a
  · split
    · rename_i ha
      apply hp.b.trimHi
      rw [Int.cast_sub]
      apply le_sub_iff_add_le.mpr
      apply (mul_le_mul_iff_left₀ (show 0 < (A:ℝ) by exact_mod_cast ha)).mp
      refine le_trans ?_ ((ineq.le.trans hi).trans (mul_up _ ha))
      rw [mul_comm (b+_),add_comm b]
      exact (mul_le_mul_of_nonneg_left (add_le_add hr.1 le_rfl) a0).trans
        (mul_le_mul_of_nonneg_right al ineq.b0)
    · exact hp.b

theorem Holds.turn
    (hp : p.Holds (Q*x) (Q*y) (Q*a) (Q*b)) (hs : S.Holds (Q*s)) (hr : R.Holds (Q*r))
    (hc : Corners s r x y a b) (i j : Bool) :
    (p.turn S R i j).Holds (Q*x) (Q*y) (Q*a) (Q*b) := by
  have h := (hc.turns i j).scale
  have eq (v t : ℝ) : Q * (v*t) = v*(Q*t) := by ring
  rw [eq (sign i) x,eq (sign j) y,eq (sign i) a,eq (sign j) b] at h
  have applied := (((hp.orient i j).cut hs hr h).orient i j)
  have hs2 (k : Bool) (p : ℝ) : sign k*(sign k*p) = p := by cases k <;> simp [sign]
  simpa only [Side.turn, hs2] using applied

theorem Holds.turns
    (hp : p.Holds (Q*x) (Q*y) (Q*a) (Q*b)) (hs : S.Holds (Q*s)) (hr : R.Holds (Q*r))
    (hc : Corners s r x y a b) :
    (p.turns S R).Holds (Q*x) (Q*y) (Q*a) (Q*b) := by
  have hw : |(Q:ℝ)*b| ≤ R.hi := by
    rw [abs_mul,abs_of_pos q_pos]
    exact (mul_le_mul_of_nonneg_left hc.b0 q_pos.le).trans hr.2
  let v := { p with b := p.b.clip (-R.hi) R.hi }
  have hj : v.Holds (Q*x) (Q*y) (Q*a) (Q*b) :=
    ⟨hp.x,hp.y,hp.a,hp.b.clip (by rw [Int.cast_neg]; exact (abs_le.mp hw).1) (abs_le.mp hw).2⟩
  have h1 := hj.turn hs hr hc true true
  have h2 := h1.turn hs hr hc true false
  have h3 := h2.turn hs hr hc false true
  exact h3.turn hs hr hc false false

end Side
end
end Pessimal.Cert
