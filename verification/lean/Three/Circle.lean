module

public import Three.Shapes
public import Universal.Triangle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public section

/- Convert ordinary distances, angles, circle incidence and measured
   triangle area into the coordinate expressions used by local_area_bound. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Real Set Metric

def Small (a b c : ℂ) : Prop :=
  ∃ o : ℂ, ∃ R : ℝ, 0 ≤ R ∧ R ≤ 2 ∧
    a ∈ sphere o R ∧ b ∈ sphere o R ∧ c ∈ sphere o R

def twice (A B C : Set ℂ) : ℝ :=
  Pessimal.det (center B - center A) (center C - center A)

def triangle (A B C : Set ℂ) := tri (center A) (center B) (center C)

theorem twice_eq (A B C : Set ℂ) : twice A B C =
    Heptagon.turn (point A) (point B) (point C) := rfl

theorem twice_area (A B C : Set ℂ) :
    2 * Pessimal.area (triangle A B C) = |twice A B C| :=
  tri_area _ _ _

theorem twice_swap (A B C : Set ℂ) : twice A C B = -twice A B C :=
  turn_swap (point A) (point B) (point C)

theorem area_swap (A B C : Set ℂ) :
    Pessimal.area (triangle A C B) = Pessimal.area (triangle A B C) := by
  have h := twice_area A C B
  rw [twice_swap,abs_neg] at h
  linarith only [h,twice_area A B C]

theorem distance (p q : Pt) : dist p.asC q.asC = len p q := by
  rw [len,d2_complex,sqrt_sq (norm_nonneg _),dist_comm,dist_eq_norm]

theorem squared (p q : Pt) : dist p.asC q.asC ^ 2 = d2 p q := by
  rw [distance,len_sq]

theorem obtuse (p q r : Pt) : π/2 < EuclideanGeometry.angle p.asC r.asC q.asC ↔
    len q r ^ 2 + len r p ^ 2 < len p q ^ 2 := by
  change π/2 < InnerProductGeometry.angle (p.asC-r.asC) (q.asC-r.asC) ↔ _
  rw [← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle,
    ← distance,← distance,← distance,dist_comm r.asC p.asC,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have e := norm_sub_sq_real (p.asC-r.asC) (q.asC-r.asC)
  rw [sub_sub_sub_cancel_right] at e
  constructor <;> intro h <;> linarith only [e,h]

variable {p q r : Pt}

theorem circumcenter (ht : Heptagon.turn p q r ≠ 0) :
    ∃ o, d2 o p = d2 o q ∧ d2 o p = d2 o r := by
  let dx := ((r.y-p.y) * d2 p q - (q.y-p.y) * d2 p r) / (2 * Heptagon.turn p q r)
  let dy := ((q.x-p.x) * d2 p r - (r.x-p.x) * d2 p q) / (2 * Heptagon.turn p q r)
  let o : Pt := ⟨p.x+dx,p.y+dy⟩
  have identity (a : Pt) : d2 o p = d2 o a ↔ 2 * Heptagon.inner p a o = d2 p a := by
    unfold d2 Heptagon.inner
    constructor <;> intro h <;> linarith
  refine ⟨o,(identity q).mpr ?_,(identity r).mpr ?_⟩ <;>
    simp only [Heptagon.inner,o,add_sub_cancel_left,dx,dy] <;>
    field_simp <;> unfold Heptagon.turn <;> ring

theorem Small.swap {a b c : ℂ} (h : Small a b c) : Small a c b := by
  obtain ⟨o,R,h₀,h₂,h₁,h₃,h₄⟩ := h
  exact ⟨o,R,h₀,h₂,h₁,h₄,h₃⟩

theorem Small.bound (h : Small p.asC q.asC r.asC) :
    len p q * len q r * len r p ≤ 4 * |Heptagon.turn p q r| := by
  obtain ⟨x,R,h₀,h₂,hp,hq,hr⟩ := h
  have h (a : Pt) (ha : a.asC ∈ sphere x R) : d2 (toPt x) a = R^2 := by
    rw [← squared,asC_toPt,dist_comm,mem_sphere.mp ha]
  have e := circum_identity ((h _ hp).trans (h _ hq).symm) ((h _ hp).trans (h _ hr).symm)
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (len_nonneg _ _) (len_nonneg _ _)) (len_nonneg _ _))
    (mul_nonneg (by norm_num) (abs_nonneg _))).mp
  rw [e,h _ hp,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₂ 2)
    (sq_nonneg (Heptagon.turn p q r))]

theorem Small.nondegenerate (h : Small p.asC q.asC r.asC) (hpq : p ≠ q) (hqr : q ≠ r)
    (hrp : r ≠ p) : Heptagon.turn p q r ≠ 0 := by
  intro hz
  have hh := h.bound
  rw [hz,abs_zero,mul_zero] at hh
  exact (mul_pos (mul_pos (len_pos hpq) (len_pos hqr)) (len_pos hrp)).not_ge hh

theorem small_iff (ht : Heptagon.turn p q r ≠ 0) :
    Small p.asC q.asC r.asC ↔ len p q * len q r * len r p ≤ 4 * |Heptagon.turn p q r| := by
  refine ⟨Small.bound,fun h => ?_⟩
  obtain ⟨o,eq,er⟩ := circumcenter ht
  have he := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (len_nonneg _ _) (len_nonneg _ _)) (len_nonneg _ _)) h 2
  rw [circum_identity eq er,mul_pow,sq_abs] at he
  have hR : len o p ≤ 2 := by
    apply (sq_le_sq₀ (len_nonneg _ _) (by norm_num)).mp
    rw [len_sq]
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ht)
    linarith only [he]
  refine ⟨o.asC,len o p,len_nonneg _ _,hR,?_,?_,?_⟩
  · rw [mem_sphere,dist_comm,distance]
  · rw [mem_sphere,dist_comm,distance,len,len,eq]
  · rw [mem_sphere,dist_comm,distance,len,len,er]

theorem small_iff_ccw (ht : 0 < Heptagon.turn p q r) :
    Small p.asC q.asC r.asC ↔ len p q * len q r * len r p ≤ 4 * Heptagon.turn p q r := by
  rw [small_iff ht.ne',abs_of_pos ht]

end
end Pessimal.Seven.Three
