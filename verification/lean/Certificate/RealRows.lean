module
public import Certificate.Fan

@[expose] public section

namespace Pessimal.Cert
noncomputable section
open Finset

/- The real inequalities used by the finite part. Coordinates have been
   multiplied by U and areas by U². Thus the target parallelogram area
   is U times the height of the vertical rectangle. -/

structure RealPolygon where
  point : ℕ → ℂ
  edge : ℕ → ℂ
  cap : ℕ → ℝ
  height : ℝ

namespace RealPolygon

def target (r : RealPolygon) : ℝ := U * r.height

def test (r : RealPolygon) (i k : ℕ) (t : ℝ) : ℂ :=
  r.point i - r.point k + t • r.edge i

def support (r : RealPolygon) (n : ℕ) (p : ℂ) : Prop :=
  ∀ j < n, det (p-r.point j) (r.edge j) ≤ r.cap j

def need (r : RealPolygon) (n : ℕ) (x : ℂ) : Prop :=
  ∃ (t : ℝ) (p q a : ℂ), 1 ≤ t ∧
    r.support n p ∧ r.support n (p + (t/2) • x) ∧
    r.support n q ∧ r.support n (q + (t/2) • x) ∧
    r.support n a ∧ r.support n (a + t • x) ∧
    2 * r.target * (2-t) ≤ det x (p-q)

def roof (r : RealPolygon) (a i c : ℕ) : Prop :=
  0 < det (r.edge a) (r.edge c) →
  r.cap i * det (r.edge a) (r.edge c) ≤
    max 0 (det (r.edge a) (r.edge i)) * max 0 (det (r.edge i) (r.edge c))

structure Legal (r : RealPolygon) (n : ℕ) : Prop where
  edge : ∀ i < n, r.edge i = r.point ((i+1)%n) - r.point i
  cap : ∀ i < n, 0 ≤ r.cap i
  single : ∀ i < n, r.roof ((i+(n-1))%n) i ((i+1)%n)
  chords : ∀ i < n, ∀ k < n, ∀ t ∈ Set.Icc (0:ℝ) 1,
    0 < det (r.test i k t) (r.edge i) → r.need n (r.test i k t)

def value (r : RealPolygon) (n : ℕ) (f : Col) : ℝ :=
  ∑ j ∈ range n, (f j:ℝ) * r.cap j

variable (r : RealPolygon) (n : ℕ)

theorem value_entry {i : ℕ} (hi : i < n) (w : ℤ) :
    r.value n (entry i w) = (w:ℝ) * r.cap i := by
  unfold value
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [entry]
  intro j hj hji
  have h : Nat.beq i j = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact hji (Nat.eq_of_beq_eq_true he).symm
  simp [entry,h]

theorem value_add (f g : Col) :
    r.value n (fun j => f j + g j) = r.value n f + r.value n g := by
  simp [value,add_mul,sum_add_distrib]

theorem value_mul (f : Col) (w : ℤ) :
    r.value n (fun j => w*f j) = (w:ℝ) * r.value n f := by
  simp [value,mul_sum,mul_assoc]

@[simp] theorem value_zero : r.value n (fun _ => 0) = 0 := by simp [value]

end RealPolygon

namespace Polygon

theorem n_pos (g : Polygon) : 0 < g.n := by
  unfold n nverts
  cases g.oct <;> decide

theorem idx_lt (g : Polygon) (i : ℕ) : g.idx i < g.n := Nat.mod_lt _ g.n_pos

theorem next_lt (g : Polygon) (i : ℕ) : g.next i < g.n := g.idx_lt _

theorem prev_lt (g : Polygon) (i : ℕ) : g.prev i < g.n := g.idx_lt _

structure Represents (g : Polygon) (r : RealPolygon) (z : Dev) : Prop where
  cube : Cube z
  point : ∀ i < g.n, (g.p i).Has z (r.point i)
  edge : ∀ i < g.n, (g.e i).Has z (r.edge i)
  height : g.D.Has z r.height
  line : ∀ i < g.n, ∀ f : ℤ,
    (g.atLine i f).Has z (r.point i + ((f:ℝ)/G) • r.edge i)
  test : ∀ i < g.n, ∀ k < g.n, ∀ t : ℤ,
    (g.halfX i k t).Has z ((1/2:ℝ) • r.test i k ((t:ℝ)/G))

variable {g : Polygon} {r : RealPolygon} {z : Dev}

theorem Represents.gap (h : g.Represents r z) (legal : r.Legal g.n)
    {k j : ℕ} (hk : k < g.n) (hj : j < g.n) :
    0 ≤ (g.gap k j : ℝ) ∧ det (r.point j-r.point k) (r.edge j) ≤ (g.gap k j:ℝ) := by
  unfold Polygon.gap
  cases htest : Nat.beq k j || Nat.beq k (g.next j) with
  | true =>
    simp only [Bool.or_eq_true] at htest
    rcases htest with h1|h2
    · rw [Nat.eq_of_beq_eq_true h1]
      simp
    · rw [Nat.eq_of_beq_eq_true h2,legal.edge j hj]
      change _ ∧ det (r.point j - r.point (g.next j)) (r.point (g.next j) - r.point j) ≤ _
      rw [← neg_sub,neg_det,det_self]
      simp
  | false =>
    have he := Form.of_cross ((h.point j hj).sub (h.point k hk)) (h.edge j hj) h.cube
    simp only [Bool.cond_false,Int.cast_max,Int.cast_zero]
    exact ⟨le_max_left _ _,le_max_of_le_right (he.upper h.cube)⟩

end Polygon
end
end Pessimal.Cert
