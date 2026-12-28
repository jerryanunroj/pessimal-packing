module

public import Heptagon.Envelope

@[expose] public section

namespace Heptagon
noncomputable section

/-- Ordered side lengths s ≤ r ≤ l and the area K of a Delaunay triangle.
    The radius bound R ≤ 2 gives l ≤ 4 and l*s*r = 4*K*R ≤ 8*K. -/
structure MetricData (s r l K : ℝ) : Prop where
  smallest : m ≤ s
  order1 : s ≤ r
  order2 : r ≤ l
  largest : l ≤ 4
  radius : l*s*r ≤ 8*K
  pos : 0 ≤ K
  area : heron (l^2) (s^2) (r^2) = 16*K^2

private theorem square_compare {x k : ℝ} (hk : 0 ≤ k) (hh : 16*x^2 < 16*k^2) :
    x < k := by
  by_contra! h
  linarith [pow_le_pow_left₀ hk h 2]

namespace MetricData
variable {s r l K : ℝ}

theorem s_nonneg (h : MetricData s r l K) : 0 ≤ s := by linarith [h.smallest,m_lo]
theorem r_nonneg (h : MetricData s r l K) : 0 ≤ r := h.s_nonneg.trans h.order1
theorem l_nonneg (h : MetricData s r l K) : 0 ≤ l := h.r_nonneg.trans h.order2
theorem first (h : MetricData s r l K) : μ ≤ s^2 :=
  m_sq.trans (pow_le_pow_left₀ (by linarith [m_lo]) h.smallest 2)
theorem ord1 (h : MetricData s r l K) : s^2 ≤ r^2 := pow_le_pow_left₀ h.s_nonneg h.order1 2
theorem ord2 (h : MetricData s r l K) : r^2 ≤ l^2 := pow_le_pow_left₀ h.r_nonneg h.order2 2
theorem second (h : MetricData s r l K) : μ ≤ r^2 := h.first.trans h.ord1

theorem medium (h : MetricData s r l K) (lo : cut ≤ l) (hi : l ≤ long) :
    top + cap s + cap r < K := by
  have hx := pow_le_pow_left₀ (by norm_num [cut]) lo 2
  have hu := pow_le_pow_left₀ h.l_nonneg hi 2
  exact medium_area h.pos h.area ⟨h.first,h.ord1.trans h.ord2⟩ ⟨h.second,h.ord2⟩
    (first_box ⟨hx,hu⟩ (clamp_mem h.first) (clamp_mem h.second))

theorem single_obtuse (h : MetricData s r l K) (lo : long ≤ l) :
    top - toll + cap s + cap r < K := by
  rcases le_total l far with hi|hi
  · have hx := pow_le_pow_left₀ (by norm_num [long]) lo 2
    have hu := pow_le_pow_left₀ h.l_nonneg hi 2
    exact medium_area h.pos h.area ⟨h.first,h.ord1.trans h.ord2⟩ ⟨h.second,h.ord2⟩
      (second_box ⟨hx,hu⟩ (clamp_mem h.first) (clamp_mem h.second))
  · have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi h.s_nonneg) h.r_nonneg
    exact far_area h.pos h.first h.second (hl.trans h.radius) h.s_nonneg h.r_nonneg

theorem single_acute (h : MetricData s r l K) (lo : long ≤ l)
    (acute : l^2 ≤ s^2+r^2) : 204/100 < K := by
  have hx := pow_le_pow_left₀ (by norm_num [long]) lo 2
  have sm := h.first
  unfold long at hx
  unfold μ at sm
  apply square_compare h.pos
  rw [← h.area]
  rcases le_total (s^2) (l^2/2) with small|big
  · have low := heron_mid (sq_nonneg s) (by linarith : 0 ≤ l^2-s^2)
      (le_refl (s^2)) (by linarith : l^2-s^2 ≤ r^2) (h.ord1.trans h.ord2) h.ord2
    have cmp := mul_nonneg (sub_nonneg.mpr sm) (by linarith : 0 ≤ l^2-s^2-32469/10000)
    unfold heron at *
    linarith
  · have low := heron_mid (by linarith : 0 ≤ l^2/2) (by linarith : 0 ≤ l^2/2)
      big (big.trans h.ord1) (h.ord1.trans h.ord2) h.ord2
    have cmp := pow_le_pow_left₀ (by norm_num) hx 2
    unfold heron at *
    linarith

theorem acute_product (h : MetricData s r l K) (acute : l^2 ≤ s^2+r^2) :
    3*s^2*r^2 ≤ 16*K^2 := by
  have he := h.area
  unfold heron at he
  have hl : 0 ≤ s^2+r^2-l^2 := by linarith
  have hu : s^2+r^2-l^2 ≤ s^2 := by linarith [h.ord2]
  have bound := mul_le_mul hu (hu.trans h.ord1) hl (sq_nonneg s)
  linarith

theorem two_acute (h : MetricData s r l K) (lo : long ≤ r)
    (acute : l^2 ≤ s^2+r^2) : 225/100 < K := by
  have hx := pow_le_pow_left₀ (by norm_num [long]) lo 2
  have hb := mul_le_mul h.first hx (sq_nonneg _) (sq_nonneg s)
  unfold long μ at hb
  apply square_compare h.pos
  linarith [h.acute_product acute]

theorem three_acute (h : MetricData s r l K) (lo : long ≤ s)
    (acute : l^2 ≤ s^2+r^2) : 36/10 < K := by
  have hx := pow_le_pow_left₀ (by norm_num [long]) lo 2
  have hb := mul_le_mul hx (hx.trans h.ord1) (sq_nonneg _) (sq_nonneg s)
  unfold long at hb
  apply square_compare h.pos
  linarith [h.acute_product acute]

theorem two_obtuse (h : MetricData s r l K) (lo : long ≤ r)
    (obt : s^2+r^2 < l^2) : s < long ∧ 189/100 < K := by
  have hr := pow_le_pow_left₀ (by norm_num [long]) lo 2
  have hl := pow_le_pow_left₀ h.l_nonneg h.largest 2
  constructor
  · by_contra! hn
    have hs := pow_le_pow_left₀ (by norm_num [long]) hn 2
    unfold long at hr hs
    linarith
  · have hs : 9/5 ≤ s := m_lo.trans h.smallest
    have hb := mul_le_mul (mul_le_mul (lo.trans h.order2) hs (by norm_num) h.l_nonneg)
       lo (by norm_num [long]) (mul_nonneg h.l_nonneg h.s_nonneg)
    unfold long at hb
    linarith [h.radius]

end MetricData
end
end Heptagon
