module

public import Heptagon.Packing

@[expose] public section

/- The attaining packing. On different cosets, one of the four outward
   normals at angles ±3t, ±5t always separates the two polygons. -/
namespace Heptagon
noncomputable section
open Real
open scoped Classical

theorem d_pos : 0 < d := by linarith [d_bounds.1]
theorem Y_bounds : 3/2 < Y ∧ Y < 2 := by
  have a : 37/10 < 10*u^2-u-7/2 := by linarith [u2_bounds.1,u_bounds.2]
  have b : 10*u^2-u-7/2 < 4 := by linarith [u2_bounds.2,u_bounds.1]
  unfold Y
  exact ⟨by linarith [mul_le_mul v_bounds.1.le a.le (by norm_num) v_pos.le],
    by linarith [mul_le_mul v_bounds.2.le b.le (by linarith) (by norm_num)]⟩

theorem Y_pos : 0 < Y := by linarith [Y_bounds.1]

def coset (a b : ℝ) : Set Pt :=
  {p | (∃ j : ℤ, p.x = j*d+a) ∧ (∃ k : ℤ, p.y = k*(2*Y)+b)}

def doubleLattice : Set Pt := coset 0 0 ∪ coset X Y
def latticeMark (p : Pt) : ℝ := if p ∈ coset 0 0 then t else 0

variable {a b c : ℝ} {p q z : Pt} {ω : Pt → ℝ}

theorem horizontal_offset (hp : p ∈ coset 0 0) (hq : q ∈ coset X Y) :
    X ≤ q.x-p.x ∨ q.x-p.x ≤ X-d := by
  obtain ⟨i,hi⟩ := hp.1
  obtain ⟨j,hj⟩ := hq.1
  rcases le_or_gt i j with e|e
  · have h : (i:ℝ) ≤ j := by exact_mod_cast e
    exact Or.inl (by linarith [mul_le_mul_of_nonneg_right h d_pos.le])
  · have h : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    exact Or.inr (by linarith [mul_le_mul_of_nonneg_right h d_pos.le])

theorem vertical_offset (hp : p ∈ coset 0 0) (hq : q ∈ coset X Y) :
    Y ≤ q.y-p.y ∨ Y ≤ p.y-q.y := by
  obtain ⟨i,hi⟩ := hp.2
  obtain ⟨j,hj⟩ := hq.2
  rcases le_or_gt i j with e|e
  · have h : (i:ℝ) ≤ j := by exact_mod_cast e
    exact Or.inl (by linarith [mul_le_mul_of_nonneg_right h Y_pos.le])
  · have h : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    exact Or.inr (by linarith [mul_le_mul_of_nonneg_right h Y_pos.le])

theorem cosets_disjoint (hp : p ∈ coset 0 0) (hq : p ∈ coset X Y) : False := by
  rcases vertical_offset hp hq with e|e <;> linarith [Y_pos]

theorem mark0 (hp : p ∈ coset 0 0) : latticeMark p = t := by
  rw [latticeMark,ite_eq_left hp]
theorem mark1 (hp : p ∈ coset X Y) : latticeMark p = 0 := by
  rw [latticeMark,ite_eq_right (fun h => cosets_disjoint h hp)]

theorem interior_proj (h : interiorAt c p z) (e : Same (-a) (-c)) :
    (z.x-p.x)*cos a + (z.y-p.y)*sin a < u := by
  obtain ⟨k,ek⟩ := e
  have v := h k
  rw [← ek,Real.cos_neg,Real.sin_neg] at v
  linarith

theorem opposite_clear (hp : ω p = t) (hq : ω q = 0)
    (lift : Same (-a) (-t)) (sep : 2*u ≤ (q.x-p.x)*cos a + (q.y-p.y)*sin a) :
    Nonoverlap ω p q := by
  intro z ip iq
  rw [hp] at ip
  rw [hq] at iq
  have k : Same (-(a-π)) (-(0:ℝ)) := by
    obtain ⟨j,hj⟩ := lift
    exact ⟨j+3,by push_cast; linarith [t_seven]⟩
  have h := interior_proj iq k
  rw [Real.cos_sub_pi,Real.sin_sub_pi] at h
  linarith [interior_proj ip lift]

theorem both_clear (hp : p ∈ coset 0 0) (hq : q ∈ coset X Y)
    (lift : Same (-a) (-t)) (s : 0 ≤ sin a)
    (sep : 2*u ≤ (q.x-p.x)*cos a + Y*sin a) :
    Nonoverlap latticeMark p q := by
  rcases vertical_offset hp hq with v|v
  · exact opposite_clear (mark0 hp) (mark1 hq) lift
      (by linarith [mul_le_mul_of_nonneg_right v s])
  · have k : Same (- -a) (-t) := lift.neg.trans ⟨1,by push_cast; ring⟩
    apply opposite_clear (mark0 hp) (mark1 hq) k
    rw [Real.cos_neg,Real.sin_neg]
    linarith [mul_le_mul_of_nonneg_right v s]

theorem cross_clear (hp : p ∈ coset 0 0) (hq : q ∈ coset X Y) :
    Nonoverlap latticeMark p q := by
  rcases horizontal_offset hp hq with x|x
  · have s : 0 ≤ sin (3*t) := by linarith [sin3_bounds]
    have c : 0 ≤ cos (3*t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [t_seven,t_pos],by linarith [t_seven,t_pos]⟩
    exact both_clear hp hq ⟨-1,by push_cast; ring⟩ s
      (by linarith [contact_left,mul_le_mul_of_nonneg_right x c])
  · have s : 0 ≤ sin (5*t) := by
      rw [sin_5t]
      exact mul_nonneg (mul_nonneg (by norm_num) v_pos.le) u_pos.le
    have c : cos (5*t) ≤ 0 := by rw [cos_5t]; linarith [u2_bounds.1]
    exact both_clear hp hq ⟨-2,by push_cast; ring⟩ s
      (by linarith [contact_right,mul_le_mul_of_nonpos_right x c])

theorem horizontal_clear (hp : ω p = c) (hq : ω q = c) (mark : c = t ∨ c = 0)
    (gap : d ≤ q.x-p.x) : Nonoverlap ω p q := by
  intro z ip iq
  rw [hp] at ip
  rw [hq] at iq
  have unit (v : Pt) (e : interiorAt c v z) : -1 < z.x-v.x ∧ z.x-v.x < 1 := by
    have a := interior_disk e
    unfold d2 at a
    constructor <;> nlinarith [sq_nonneg (z.y-v.y)]
  have x := unit p ip
  have y := unit q iq
  unfold d at gap
  rcases mark with rfl|rfl
  · have k : Same (-π) (-t) := ⟨-3,by push_cast; linarith [t_seven]⟩
    have h := interior_proj iq k
    rw [Real.cos_pi,Real.sin_pi] at h
    linarith
  · have h := interior_proj ip (Same.refl (-0))
    rw [Real.cos_zero,Real.sin_zero] at h
    linarith

theorem same_clear (hp : p ∈ coset a b) (hq : q ∈ coset a b) (ne : p ≠ q)
    (ep : ω p = c) (eq : ω q = c) (mark : c = t ∨ c = 0) : Nonoverlap ω p q := by
  obtain ⟨⟨i,hi⟩,k,hk⟩ := hp
  obtain ⟨⟨j,hj⟩,l,hl⟩ := hq
  rcases lt_trichotomy i j with h|h|h
  · have e : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact horizontal_clear ep eq mark (by linarith [mul_le_mul_of_nonneg_right e d_pos.le])
  · subst j
    have hn : k ≠ l := by
      rintro rfl
      exact ne (Pt.ext (hi.trans hj.symm) (hk.trans hl.symm))
    apply distant
    unfold d2
    rcases lt_or_gt_of_ne hn with g|g
    · have e : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      have m : 2 ≤ q.y-p.y := by linarith [mul_le_mul_of_nonneg_right e Y_pos.le,Y_bounds.1]
      nlinarith [sq_nonneg (q.x-p.x)]
    · have e : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      have m : 2 ≤ p.y-q.y := by linarith [mul_le_mul_of_nonneg_right e Y_pos.le,Y_bounds.1]
      nlinarith [sq_nonneg (q.x-p.x)]
  · have e : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    exact (horizontal_clear eq ep mark (by linarith [mul_le_mul_of_nonneg_right e d_pos.le])).symm

theorem lattice_clear (hp : p ∈ doubleLattice) (hq : q ∈ doubleLattice) (ne : p ≠ q) :
    Nonoverlap latticeMark p q := by
  rcases hp with u|u <;> rcases hq with v|v
  · exact same_clear u v ne (mark0 u) (mark0 v) (Or.inl rfl)
  · exact cross_clear u v
  · exact (cross_clear v u).symm
  · exact same_clear u v ne (mark1 u) (mark1 v) (Or.inr rfl)

end
end Heptagon
