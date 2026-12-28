module
public import Certificate.RealRows

@[expose] public section

namespace Pessimal.Cert.Polygon
noncomputable section

variable {g : Polygon} {r : RealPolygon} {z : Dev}

theorem Represents.term (h : g.Represents r z) (legal : r.Legal g.n)
    {p : ℂ} (hp : r.support g.n p) {j k : ℕ} (hj : j < g.n) (hk : k < g.n)
    {α : ℝ} {A : ℤ} (pa : 0 ≤ α) (ha : P*α ≤ (A:ℝ)) :
    P * α * det (p-r.point k) (r.edge j) ≤ A * r.cap j + A * (g.gap k j:ℝ) ∧
      (α = 0 → P * α * det (p-r.point k) (r.edge j) ≤ A * r.cap j) := by
  obtain ⟨hg,hj'⟩ := h.gap legal hk hj
  have ha' := mul_nonneg p_pos.le pa
  constructor
  · have ht : det (p-r.point k) (r.edge j) ≤ r.cap j + g.gap k j := by
      rw [← sub_add_sub_cancel p (r.point j) (r.point k),add_det]
      exact add_le_add (hp j hj) hj'
    rw [← mul_add]
    exact le_trans (mul_le_mul_of_nonneg_left ht ha')
      (mul_le_mul_of_nonneg_right ha (add_nonneg (legal.cap j hj) hg))
  · intro eq
    rw [eq,mul_zero,zero_mul]
    exact mul_nonneg (ha'.trans ha) (legal.cap j hj)

theorem Represents.two (h : g.Represents r z) (legal : r.Legal g.n)
    {p : ℂ} (hp : r.support g.n p) {Z : Vec} {v : ℂ} (hv : Z.Has z v)
    {k a b : ℕ} (hk : k < g.n) (ha : a < g.n) (hb : b < g.n)
    (ok : (g.two Z k a b).ok = true) :
    P * det (p-r.point k) v ≤ r.value g.n (g.two Z k a b).col + (g.two Z k a b).cost := by
  obtain ⟨α,β,pa,pb,e,hα,hβ⟩ :=
    cone_ok h.cube hv (h.edge a ha) (h.edge b hb) ok
  have h1 := (h.term legal hp ha hk pa hα.2).1
  have h2 := (h.term legal hp hb hk pb hβ.2).1
  dsimp only [Polygon.two]
  rw [e,det_add,det_smul,det_smul,RealPolygon.value_add,RealPolygon.value_entry _ _ ha,
    RealPolygon.value_entry _ _ hb,Int.cast_add,Int.cast_mul,Int.cast_mul]
  linarith

theorem Represents.three (h : g.Represents r z) (legal : r.Legal g.n)
    {p : ℂ} (hp : r.support g.n p) {Z : Vec} {v : ℂ} (hv : Z.Has z v)
    {k b : ℕ} (hk : k < g.n) (hb : b < g.n)
    (ok : (g.three Z k b).ok = true) :
    P * det (p-r.point k) v ≤ r.value g.n (g.three Z k b).col + (g.three Z k b).cost := by
  let a := g.prev b
  let c := g.next b
  have ha : a < g.n := g.prev_lt b
  have hc : c < g.n := g.next_lt b
  obtain ⟨α,β,γ,pa,pb,pc,off,e,hα,hβ,hγ⟩ :=
    fan_ok h.cube hv (h.edge a ha) (h.edge b hb) (h.edge c hc) ok
  have h1 := h.term legal hp ha hk pa hα
  have h2 := (h.term legal hp hb hk pb hβ).1
  have h3 := h.term legal hp hc hk pc hγ
  dsimp only [Polygon.three]
  rw [e,det_add,det_add,det_smul,det_smul,det_smul,
    RealPolygon.value_add,RealPolygon.value_add,
    RealPolygon.value_entry _ _ ha,RealPolygon.value_entry _ _ hb,RealPolygon.value_entry _ _ hc,
    Int.cast_add,Int.cast_max,Int.cast_mul,Int.cast_mul,Int.cast_mul]
  let f := fan Z (g.e a) (g.e b) (g.e c)
  let A := f.left * (g.gap k a:ℝ)
  let C := f.right * (g.gap k c:ℝ)
  rcases off with hα'|hγ'
  · linarith only [h1.2 hα',h2,h3.1,le_max_right A C]
  · linarith only [h1.1,h2,h3.2 hγ',le_max_left A C]


theorem Represents.stretch (h : g.Represents r z) (legal : r.Legal g.n)
    {s : Hint} (hi : s.i < g.n) (hk : s.k < g.n) (ha : s.a < g.n) (hb : s.b < g.n)
    {t μ : ℝ} {p : ℂ} (hp : r.support g.n p)
    (hq : r.support g.n (p + μ • r.test s.i s.k t))
    {w : ℤ} (hw : 0 ≤ (w:ℝ)) (ok : (g.ray s w).ok = true) :
    (w:ℝ) * (P * ((μ-1) * det (r.test s.i s.k t) (r.edge s.i))) ≤
      w * (P * r.cap s.i + r.value g.n (g.ray s w).col + (g.ray s w).cost) := by
  by_cases h0 : w = 0
  · simp [h0]
  have hv : P * det (p-r.point s.k) (-r.edge s.i) ≤
      r.value g.n (g.ray s w).col + (g.ray s w).cost := by
    rw [ray,ite_eq_right h0] at ok ⊢
    cases hm : s.mode with
    | true =>
      rw [hm] at ok
      exact h.three legal hp (h.edge s.i hi).neg hk hb ok
    | false =>
      rw [hm] at ok
      exact h.two legal hp (h.edge s.i hi).neg hk ha hb ok
  apply mul_le_mul_of_nonneg_left _ hw
  have he : (μ-1) * det (r.test s.i s.k t) (r.edge s.i) =
      det (p+μ • r.test s.i s.k t-r.point s.i) (r.edge s.i) +
      det (p-r.point s.k) (-r.edge s.i) := by
    simp only [RealPolygon.test,sub_det,add_det,smul_det,det_neg,det_self]
    ring
  rw [he, mul_add]
  linarith only [hv,mul_le_mul_of_nonneg_left (hq s.i hi) p_pos.le]

end
end Pessimal.Cert.Polygon
