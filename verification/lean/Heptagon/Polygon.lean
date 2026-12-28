module

public import Heptagon.Phases
public import Heptagon.Edge

@[expose] public section

namespace Heptagon
noncomputable section
open Real

/-- Open regular heptagon, circumradius one. The first outward normal
    has direction -A. The integer index repeats after seven steps. -/
def Inside (A x y : ℝ) : Prop :=
  ∀ n : ℤ, x*cos (A+n*(2*t)) - y*sin (A+n*(2*t)) < u

/-- Centers at (0,0) and (l,0). A and B are the angles of the two
    inward-pointing rays relative to their own outward normals.
    The second polygon is expressed in the frame turned by pi. -/
structure Apart (l A B : ℝ) : Prop where
  len : 0 ≤ l
  disjoint : ∀ x y, Inside A x y → Inside B (l-x) (-y) → False

theorem Inside.lift {A B x y : ℝ} (h : Inside A x y) (e : Same B A) : Inside B x y := by
  obtain ⟨k,rfl⟩ := e
  intro n
  rw [show A+k*(2*t)+n*(2*t) = A+(↑(k+n) : ℝ)*(2*t) by push_cast; ring]
  exact h _

theorem Inside.reflected {A x y : ℝ} (h : Inside A x y) : Inside (-A) x (-y) := by
  intro n
  rw [show -A+n*(2*t) = -(A+(↑(-n) : ℝ)*(2*t)) by push_cast; ring,
    Real.cos_neg,Real.sin_neg,neg_mul_neg]
  exact h _

theorem Inside.in_frame {A x y : ℝ} (b : ℝ) :
    Inside A x y ↔ Inside (A-b) (x*cos b-y*sin b) (x*sin b+y*cos b) := by
  have e (n : ℤ) :
      (x*cos b-y*sin b)*cos (A-b+n*(2*t)) - (x*sin b+y*cos b)*sin (A-b+n*(2*t)) =
      x*cos (A+n*(2*t)) - y*sin (A+n*(2*t)) := by
    have h : A+(n:ℝ)*(2*t) = b+(A-b+n*(2*t)) := by ring
    rw [h,Real.cos_add b,Real.sin_add b]
    ring
  exact ⟨fun h n => (e n).trans_lt (h n),fun h n => (e n).symm.trans_lt (h n)⟩

theorem Apart.lift {l A B A' B' : ℝ} (h : Apart l A B) (ha : Same A' A) (hb : Same B' B) :
    Apart l A' B' :=
  ⟨h.len, fun x y a b => h.disjoint x y (a.lift ha.symm) (b.lift hb.symm)⟩

theorem Apart.swap {l A B : ℝ} (h : Apart l A B) : Apart l B A := by
  refine ⟨h.len,?_⟩
  intro x y hx hy
  exact h.disjoint (l-x) (-y) hy (by simpa using hx)

theorem Apart.reflect {l A B : ℝ} (h : Apart l A B) : Apart l (-A) (-B) := by
  refine ⟨h.len,?_⟩
  intro x y hx hy
  exact h.disjoint x (-y) (by simpa using hx.reflected) (by simpa using hy.reflected)

theorem Apart.incirc {l A B : ℝ} (h : Apart l A B) : m ≤ l := by
  by_contra! he
  unfold m at he
  have half (Z : ℝ) : Inside Z (l/2) 0 := by
    intro n
    rw [zero_mul,sub_zero]
    have e := mul_le_mul_of_nonneg_left (Real.cos_le_one (Z+n*(2*t)))
      (by linarith [h.len] : 0 ≤ l/2)
    linarith
  exact h.disjoint (l/2) 0 (half A) (by rw [show l-l/2=l/2 by ring,neg_zero]; exact half B)

theorem Apart.normal_frame {l A B : ℝ} (h : Apart l A B) {X Y : ℝ} (hp : Inside 0 X Y)
    (hq : Inside (B-A) (l*cos A-X) (l*sin A-Y)) : False := by
  let x := X*cos A+Y*sin A
  let y := -X*sin A+Y*cos A
  have he : x*cos A-y*sin A = X := by
    unfold x y
    linarith [congrArg (fun k : ℝ => X*k) (Real.sin_sq_add_cos_sq A)]
  have hf : x*sin A+y*cos A = Y := by
    unfold x y
    linarith [congrArg (fun k : ℝ => Y*k) (Real.sin_sq_add_cos_sq A)]
  apply h.disjoint x y
  · rw [Inside.in_frame A,sub_self,he,hf]
    exact hp
  · rw [Inside.in_frame A,show (l-x)*cos A - -y*sin A = l*cos A-X by linarith,
      show (l-x)*sin A + -y*cos A = l*sin A-Y by linarith]
    exact hq

theorem scale_strict {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) {x : ℝ} (hx : x ≤ u) :
    r*x < u := by
  have e := mul_lt_mul_of_pos_right hu u_pos
  linarith [mul_le_mul_of_nonneg_left hx hr]

theorem scaled_vertex {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (q : ℝ) :
    Inside q (r*cos (t-q)) (r*sin (t-q)) := by
  intro n
  have hc := scale_strict hr hu (cos_vertex n)
  rw [show t+n*(2*t) = t-q+(q+n*(2*t)) by ring,Real.cos_add] at hc
  linarith

theorem scaled_side {r y : ℝ} (hr : 0 ≤ r) (hu : r < 1) (hb : |y| ≤ r*v) :
    Inside 0 (r*u) y := by
  intro k
  rw [zero_add]
  have e₁ := scale_strict hr hu (cos_vertex k)
  have e₂ := scale_strict hr hu (cos_vertex_neg k)
  rw [Real.cos_add] at e₁
  rw [Real.cos_add,Real.cos_neg,Real.sin_neg] at e₂
  change r*(u*cos (k*(2*t))-v*sin (k*(2*t))) < u at e₁
  change r*(u*cos (k*(2*t))- -v*sin (k*(2*t))) < u at e₂
  obtain ⟨lo,hi⟩ := abs_le.mp hb
  rcases le_total 0 (sin (k*(2*t))) with g|g
  · linarith [mul_le_mul_of_nonneg_right lo g]
  · linarith [mul_le_mul_of_nonpos_right hi g]

end
end Heptagon
