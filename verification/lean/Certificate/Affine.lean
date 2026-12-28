module
public import Certificate.Radius
public import Certificate.Forms
public import Certificate.Geometry

@[expose] public section

namespace Pessimal.Cert
noncomputable section
open Finset

abbrev Dev := ℕ → ℝ
def Cube (z : Dev) : Prop := ∀ i < 7, |z i| ≤ 1

namespace Slope

def Has (x : Slope) (z : Dev) (v : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, Encoded x f ∧ ∑ i ∈ range 7, (f i : ℝ) * z i = v

variable {z : Dev} {x y : Slope} {u v : ℝ}

theorem at_zero (z : Dev) : zero.Has z 0 := by
  exact ⟨fun _ => 0, ⟨by simp [zero], by simp [zero]⟩, by simp⟩

theorem at_coord (z : Dev) (a : ℤ) {i : ℕ} (hi : i < 7) :
    (coord i a).Has z ((a : ℝ) * z i) := by
  refine ⟨fun j => if j = i then a else 0, ⟨?_, ?_⟩, ?_⟩
  · change a * (↑(B^i : ℕ) : ℤ) = _
    simp [ite_mul, hi]
  · intro j _
    change (if j = i then a else 0).natAbs ≤ a.natAbs
    split <;> simp
  · simp [ite_mul,hi]

theorem Has.neg (hx : x.Has z u) : x.neg.Has z (-u) := by
  obtain ⟨f,h,rfl⟩ := hx
  refine ⟨fun j => -f j,⟨?_,?_⟩,?_⟩
  · change -x.code = _
    rw [h.code]
    simp [neg_mul]
  · simpa [Slope.neg] using h.bound
  · simp [neg_mul]

theorem Has.add (hx : x.Has z u) (hy : y.Has z v) : (x.add y).Has z (u+v) := by
  obtain ⟨f,h,rfl⟩ := hx
  obtain ⟨g,k,rfl⟩ := hy
  refine ⟨fun j => f j + g j,⟨?_,?_⟩,?_⟩
  · change x.code + y.code = _
    rw [h.code,k.code]
    simp only [add_mul, sum_add_distrib]
  · exact fun i hi => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h.bound i hi) (k.bound i hi))
  · simp [add_mul,sum_add_distrib]

theorem Has.sub (hx : x.Has z u) (hy : y.Has z v) : (x.sub y).Has z (u-v) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Has.mul (hx : x.Has z u) (k : ℤ) : (x.mul k).Has z (u*k) := by
  obtain ⟨f,h,rfl⟩ := hx
  refine ⟨fun j => f j * k,⟨?_,?_⟩,?_⟩
  · change x.code * k = _
    rw [h.code,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · intro i hi
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (h.bound i hi)
  · rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

theorem Has.bound (hx : x.Has z u) (hz : Cube z) : |u| ≤ (x.radius : ℝ) := by
  obtain ⟨f,h,rfl⟩ := hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (Nat.cast_le.mpr h.le_radius : (↑(∑ i ∈ range 7, (f i).natAbs) : ℝ) ≤ _)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  simpa using (mul_le_mul_of_nonneg_left (hz i (mem_range.mp hi)) (abs_nonneg (f i : ℝ)))

end Slope

namespace Lin

def Has (x : Lin) (z : Dev) (v : ℝ) : Prop := x.f.Has z (v-x.c)

variable {z : Dev} {x y : Lin} {u v : ℝ}

theorem at_const (z : Dev) (a : ℤ) : (const a).Has z a := by
  simpa [Has, const] using Slope.at_zero z

theorem at_coord (z : Dev) (b : Range) {i : ℕ} (hi : i < 7) :
    (coord b i).Has z (2 * (b.lo + (b.hi:ℝ)) + 2 * (b.hi - (b.lo:ℝ)) * z i) := by
  simpa [Has,coord] using Slope.at_coord z (2 * (b.hi - b.lo)) hi

theorem at_halfCoord (z : Dev) (b : Range) {i : ℕ} (hi : i < 7) :
    (halfCoord b i).Has z ((b.lo + (b.hi:ℝ)) + (b.hi - (b.lo:ℝ)) * z i) := by
  simpa [Has,halfCoord] using Slope.at_coord z (b.hi - b.lo) hi

theorem Has.neg (hx : x.Has z u) : x.neg.Has z (-u) := by
  unfold Lin.Has at *
  dsimp [Lin.neg]
  rw [Int.cast_neg,show -u - -(x.c:ℝ) = -(u-x.c) by ring]
  exact hx.neg

theorem Has.add (hx : x.Has z u) (hy : y.Has z v) : (x.add y).Has z (u+v) := by
  unfold Lin.Has at *
  dsimp [Lin.add]
  rw [Int.cast_add, show u+v-((x.c:ℝ)+y.c) = (u-x.c)+(v-y.c) by ring]
  exact hx.add hy

theorem Has.sub (hx : x.Has z u) (hy : y.Has z v) : (x.sub y).Has z (u-v) := by
  unfold Lin.Has at *
  dsimp [Lin.sub]
  rw [Int.cast_sub, show u-v-((x.c:ℝ)-y.c) = (u-x.c)-(v-y.c) by ring]
  exact hx.sub hy

theorem Has.mul (hx : x.Has z u) (k : ℤ) : (x.mul k).Has z (u*k) := by
  unfold Lin.Has at *
  dsimp [Lin.mul]
  rw [Int.cast_mul, ← sub_mul]
  exact hx.mul k

theorem Has.bound (hx : x.Has z u) (hz : Cube z) : |u - x.c| ≤ (x.rad:ℝ) := by
  unfold Lin.Has at hx
  simpa [Lin.rad] using hx.bound hz

theorem Has.range (hx : x.Has z u) (hz : Cube z) :
    (x.range.lo : ℝ) ≤ u ∧ u ≤ (x.range.hi : ℝ) := by
  obtain ⟨h1,h2⟩ := abs_le.mp (hx.bound hz)
  simp only [Lin.range, Int.cast_sub, Int.cast_add]
  constructor <;> linarith

end Lin
end
end Pessimal.Cert
