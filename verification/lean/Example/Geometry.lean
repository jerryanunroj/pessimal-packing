module

public import Packing.Horizontal
public import KernelH.Numerics

@[expose] public section

/- The slide of Figure 3, with the article's vertex at 1.
   We work in the fixed heptagon H and identify a side by its normal angle. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Real Set Metric
open scoped ComplexConjugate

def V (s : ℝ) : ℂ := ⟨d,s⟩
def W (s : ℝ) : ℂ := ⟨X-s*sin (3*t), Y+s*cos (3*t)⟩
def B (s : ℝ) : ℂ := conj (W (-s))
def z (s : ℝ) : ℂ := V s / 2

/-- Endpoints of the full-width chord. Its right endpoint is 1. -/
def left (s : ℝ) : ℂ := ⟨-u,-s⟩

/-- The two half-chords run from p to P and from q to Q. -/
def P (s : ℝ) : ℂ := W s / 2
def p (s : ℝ) : ℂ := (W s - V s) / 2
def Q (s : ℝ) : ℂ := B s / 2
def q (s : ℝ) : ℂ := (B s - V s) / 2

theorem B_eq (s : ℝ) : B s = ⟨X+s*sin (3*t), -Y+s*cos (3*t)⟩ := by
  apply Complex.ext <;> simp [B,W]; ring

@[simp] theorem V_conj (s : ℝ) : conj (V s) = V (-s) := by
  apply Complex.ext <;> simp [V]
@[simp] theorem z_conj (s : ℝ) : conj (z s) = z (-s) := by simp [map_ofNat,z]
theorem Q_eq (s : ℝ) : Q s = conj (P (-s)) := by simp [map_ofNat,Q,B,P]
theorem q_eq (s : ℝ) : q s = conj (p (-s)) := by simp [map_ofNat,q,B,p]
theorem width (s : ℝ) : 1 - left s = V s := by
  apply Complex.ext <;> simp [left,V,d]
theorem twice_z (s : ℝ) : 2 * z s = V s := by unfold z; ring
theorem p_end (s : ℝ) : p s + z s = P s := by unfold p z P; ring
theorem q_end (s : ℝ) : q s + z s = Q s := by unfold q z Q; ring

def normal (θ : ℝ) (x : ℂ) : ℝ := cos θ*x.re+sin θ*x.im
def tangent (θ : ℝ) (x : ℂ) : ℝ := cos θ*x.im-sin θ*x.re
def along (θ : ℝ) : ℂ := ⟨-sin θ, cos θ⟩

theorem normal_add (θ : ℝ) (x y : ℂ) :
    normal θ (x+y) = normal θ x + normal θ y := by simp [normal]; ring
theorem normal_sub (θ : ℝ) (x y : ℂ) :
    normal θ (x-y) = normal θ x - normal θ y := by simp [normal]; ring
theorem normal_smul (θ r : ℝ) (x : ℂ) :
    normal θ (r • x) = r * normal θ x := by simp [normal]; ring
theorem normal_half (θ : ℝ) (x : ℂ) : normal θ (x/2) = normal θ x / 2 := by
  simp [normal]; ring
theorem tangent_half (θ : ℝ) (x : ℂ) : tangent θ (x/2) = tangent θ x / 2 := by
  simp [tangent]; ring
theorem normal_along (θ : ℝ) : normal θ (along θ) = 0 := by simp [normal,along]; ring
theorem tangent_shift (θ : ℝ) (x : ℂ) (r : ℝ) :
    tangent θ (x+r • along θ) = tangent θ x+r := by
  simp [tangent,along]
  linarith only [congrArg (fun a : ℝ => r*a) (sin_sq_add_cos_sq θ)]
theorem normal_shift (θ : ℝ) (x : ℂ) (r : ℝ) :
    normal θ (x+r • along θ) = normal θ x := by
  rw [normal_add,normal_smul,normal_along,mul_zero,add_zero]

/-- An outward normal of H. -/
def Side (θ : ℝ) : Prop := ∃ i : ℤ, t-i*(2*t) = θ

theorem side3 : Side (3*t) := ⟨-1,by push_cast; ring⟩
theorem side5 : Side (5*t) := ⟨-2,by push_cast; ring⟩
theorem sideπ : Side π := ⟨-3,by push_cast; linarith [t_seven]⟩

variable {θ s : ℝ} {x y : ℂ}

theorem Side.neg (h : Side θ) : Side (-θ) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨1-i,by push_cast; ring⟩

theorem chart (i : ℤ) (x : ℂ) :
    axes t origin i x = (normal (t-i*(2*t)) x, tangent (t-i*(2*t)) x) := by
  apply Prod.ext <;>
    simp only [axes,origin,normal,tangent,show -t+i*(2*t) = -(t-i*(2*t)) by ring,
      cos_neg,sin_neg] <;> ring

theorem Side.le (h : Side θ) (hx : x ∈ H) : normal θ x ≤ u := by
  obtain ⟨i,rfl⟩ := h
  have hc := hx i
  rwa [chart] at hc

theorem Side.lt (h : Side θ) (hx : x ∈ interior H) : normal θ x < u := by
  obtain ⟨i,rfl⟩ := h
  rw [H,← openCopy_interior,openCopy_def] at hx
  have hc := hx i
  rwa [chart] at hc

theorem Side.inject (h : Side θ) (hn : normal θ x = normal θ y)
    (ht : tangent θ x = tangent θ y) : x = y := by
  obtain ⟨i,rfl⟩ := h
  apply axes_inj t origin i
  rw [chart,chart,hn,ht]

theorem norm_bound (hx : x ∈ H) : ‖x‖ ≤ 1 := by
  have hm := mem_closedBall.mp (copy_disk t origin hx)
  rwa [show origin.asC = 0 from rfl,dist_zero_right] at hm

theorem Side.mem_iff (h : Side θ) (hn : normal θ x = u) :
    x ∈ H ↔ |tangent θ x| ≤ v := by
  constructor
  · intro hx
    have he : normal θ x ^ 2 + tangent θ x ^ 2 = ‖x‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      unfold normal tangent
      linarith only [congrArg (fun a : ℝ => a * (x.re^2+x.im^2)) (sin_sq_add_cos_sq θ)]
    rw [hn] at he
    apply (sq_le_sq₀ (abs_nonneg _) v_pos.le).mp
    rw [sq_abs,v_sq]
    linarith only [he, pow_le_pow_left₀ (norm_nonneg _) (norm_bound hx) 2]
  · intro ht
    obtain ⟨i,rfl⟩ := h
    obtain ⟨a,ha,he⟩ := side_in_hull t origin i ht
    have e : x = a := axes_inj t origin i (by rw [chart,hn,he])
    rwa [e,H,closedCopy_hull]

/-- A point in the relative interior of this particular side. -/
structure Face (θ : ℝ) (x : ℂ) : Prop where
  side : Side θ
  eq : normal θ x = u
  strict : |tangent θ x| < v

theorem Face.mem (h : Face θ x) : x ∈ H := (h.side.mem_iff h.eq).mpr h.strict.le
theorem Face.reflect (h : Face θ x) : Face (-θ) (conj x) := by
  refine ⟨h.side.neg,?_,?_⟩
  · simpa [normal] using h.eq
  · rw [show tangent (-θ) (conj x) = -tangent θ x by simp [tangent]; ring,abs_neg]
    exact h.strict

theorem left_mem (hs : |s| ≤ v) : left s ∈ H := by
  apply (sideπ.mem_iff (by simp [normal,left])).mpr
  simpa [tangent,left] using hs

theorem small (hs : |s| ≤ 15/100) : |s| ≤ v := hs.trans (by linarith [v_bounds.1])

end
end Pessimal.Seven.Slide
