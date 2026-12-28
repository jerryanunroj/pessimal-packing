module
public import Certificate.Affine

@[expose] public section

namespace Pessimal.Cert
noncomputable section

@[simp] theorem mag_cast (a : ℤ) : (mag a : ℝ) = |(a : ℝ)| := by simp [mag]

namespace Vec

structure Has (v : Vec) (z : Dev) (p : ℂ) : Prop where
  x : v.x.Has z p.re
  y : v.y.Has z p.im

variable {z : Dev} {a b : Vec} {p q : ℂ}

theorem Has.neg (h : a.Has z p) : a.neg.Has z (-p) :=
  ⟨h.x.neg,h.y.neg⟩

theorem Has.add (h : a.Has z p) (k : b.Has z q) : (a.add b).Has z (p+q) :=
  ⟨h.x.add k.x,h.y.add k.y⟩

theorem Has.sub (h : a.Has z p) (k : b.Has z q) : (a.sub b).Has z (p-q) :=
  ⟨h.x.sub k.x,h.y.sub k.y⟩

theorem Has.mul (h : a.Has z p) (i : ℤ) : (a.mul i).Has z ((i:ℝ) • p) := by
  constructor
  · simpa only [Vec.mul,Complex.smul_re,smul_eq_mul,mul_comm] using h.x.mul i
  · simpa only [Vec.mul,Complex.smul_im,smul_eq_mul,mul_comm] using h.y.mul i

end Vec

namespace Form

def Has (a : Form) (z : Dev) (w : ℝ) : Prop :=
  ∃ u, a.lin.Has z u ∧ |w-u| ≤ (a.err : ℝ)

variable {z : Dev} {a b : Form} {u v : ℝ}

theorem from_lin {x : Lin} (h : x.Has z u) : (exactLin x).Has z u :=
  ⟨u,h, by simp [exactLin]⟩

theorem Has.add (ha : a.Has z u) (hb : b.Has z v) : (a.add b).Has z (u+v) := by
  obtain ⟨l,hl,el⟩ := ha
  obtain ⟨r,hr,er⟩ := hb
  refine ⟨l+r, hl.add hr, ?_⟩
  rw [show u+v-(l+r) = (u-l)+(v-r) by ring]
  simpa [Form.add] using (abs_add_le _ _).trans (add_le_add el er)

theorem Has.mul (ha : a.Has z u) (i : ℤ) : (a.mul i).Has z (u*i) := by
  obtain ⟨l,hl,el⟩ := ha
  refine ⟨l*i, hl.mul i, ?_⟩
  rw [← sub_mul,abs_mul]
  simpa [Form.mul] using mul_le_mul_of_nonneg_right el (abs_nonneg (i:ℝ))

theorem Has.inflate (ha : a.Has z u) {k : ℤ} (hk : |v| ≤ (k:ℝ)) :
    Has ⟨a.lin,a.err+k⟩ z (u+v) := by
  obtain ⟨l,hl,el⟩ := ha
  refine ⟨l,hl,?_⟩
  rw [show u+v-l=u-l+v by ring]
  simpa using (abs_add_le _ _).trans (add_le_add el hk)

theorem Has.center (ha : a.Has z u) (hz : Cube z) : |u-a.lin.c| ≤ (a.radius:ℝ) := by
  obtain ⟨l,hl,el⟩ := ha
  simpa [radius] using (abs_sub_le _ _ _).trans (add_le_add el (hl.bound hz))

theorem Has.lower (ha : a.Has z u) (hz : Cube z) : (a.lo:ℝ) ≤ u := by
  have hl := (abs_le.mp (ha.center hz)).1
  rw [lo,Int.cast_sub]
  linarith

theorem Has.upper (ha : a.Has z u) (hz : Cube z) : u ≤ (a.hi:ℝ) := by
  have hu := (abs_le.mp (ha.center hz)).2
  rw [hi,Int.cast_add]
  linarith

theorem Has.abs (ha : a.Has z u) (hz : Cube z) : |u| ≤ ((mag a.lin.c + a.radius:ℤ) : ℝ) := by
  rw [Int.cast_add,mag_cast]
  have h := (abs_add_le (u-a.lin.c) (a.lin.c : ℝ)).trans
    (add_le_add_left (ha.center hz) |(a.lin.c:ℝ)|)
  simpa [add_comm] using h

theorem of_cross {x y : Vec} {p q : ℂ} (hx : x.Has z p) (hy : y.Has z q) (hz : Cube z) :
    (cross x y).Has z (det p q) := by
  let r := (p.re - x.x.c) * (q.im - y.y.c) - (p.im - x.y.c) * (q.re - y.x.c)
  refine ⟨det p q - r, ?_, ?_⟩
  · have h1 := hx.x
    have h2 := hx.y
    have h3 := hy.x
    have h4 := hy.y
    unfold Lin.Has at h1 h2 h3 h4 ⊢
    let e := ((h1.mul y.y.c).add (h4.mul x.x.c)).sub ((h2.mul y.x.c).add (h3.mul x.y.c))
    dsimp only [cross]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul]
    convert e using 1
    unfold det r
    ring
  · dsimp only [cross,r]
    rw [sub_sub_cancel,Int.cast_add,Int.cast_mul,Int.cast_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hx.x.bound hz) (hy.y.bound hz) (abs_nonneg _) ((abs_nonneg _).trans (hx.x.bound hz))
    · rw [abs_mul]
      exact mul_le_mul (hx.y.bound hz) (hy.x.bound hz) (abs_nonneg _) ((abs_nonneg _).trans (hx.y.bound hz))

end Form

end
end Pessimal.Cert
