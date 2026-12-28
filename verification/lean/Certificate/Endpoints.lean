module
public import Certificate.Stretch

@[expose] public section

namespace Pessimal.Cert
noncomputable section

/-- Multiplying an affine form by a coefficient given only by an interval.
    The central multiplier is exact, the remaining product contributes to
    the symmetric error term. -/
theorem interpolate {z : Dev} (hz : Cube z) {e f : Form} {a b x : ℝ}
    {I : Range} (he : e.Has z a) (hf : f.Has z b) (hx : I.Holds x) :
    let m := (I.lo+I.hi)/2
    let w := I.hi-m
    let q := e.add (f.mul m)
    Form.Has ⟨q.lin,q.err+w*(mag f.lin.c+f.radius)⟩ z (a+b*x) := by
  intro m w q
  have hm : (m:ℝ)*2 ≤ (I.lo:ℝ)+I.hi := by
    simpa only [Int.cast_ofNat, Int.cast_add] using div_mul (I.lo+I.hi) (by decide : (0:ℤ)<2)
  have hw : |x-(m:ℝ)| ≤ (w:ℝ) := by
    dsimp only [w]
    rw [Int.cast_sub]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ht : |(x-m)*b| ≤ ((w*(mag f.lin.c+f.radius) : ℤ):ℝ) := by
    rw [abs_mul,Int.cast_mul]
    exact mul_le_mul hw (hf.abs hz) (abs_nonneg _) ((abs_nonneg _).trans hw)
  have hq : q.Has z (a+b*m) := he.add (hf.mul m)
  rw [show a+b*x=a+b*m+(x-m)*b by ring]
  exact hq.inflate ht

theorem min_product {I : Range} {x a : ℝ} {k : ℤ}
    (hx : I.Holds x) (hp : 0 ≤ x) (hk : (k:ℝ) ≤ a) :
    (↑(min (k*I.lo) (k*I.hi)) : ℝ) ≤ a*x := by
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hk hp)
  rcases le_total 0 (k:ℝ) with h|h
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hx.1 h)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hx.2 h)

/-- Add the two supporting-line inequalities for one half chord. -/
theorem project_ends {X A B L R p : ℂ} {c d α β μ σ i j t : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hi : P*α ≤ i) (hj : P*β ≤ j)
    (left : det (p-A) L ≤ c)
    (right : det (p + (μ/2) • X - B) R ≤ d)
    (e : (-σ) • X = α • L + β • R)
    (hμ : 1 ≤ μ) (ht : t ≤ det X R * (P*β)) :
    det X p * (σ * P) + (μ-1)/2*t ≤
      det X A * (σ * P) + det (B-A-(1/2:ℝ) • X) R * (P*β) + (i*c+j*d) := by
  have eq : σ * (det X p-det X A) = α * det (p-A) L + β * det (p-A) R := by
    have e' := congrArg (det (p-A)) e
    rw [det_smul,det_add,det_smul,det_smul,det_swap _ X,det_sub] at e'
    linarith
  have h1 := (mul_le_mul_of_nonneg_left left (mul_nonneg p_pos.le hα)).trans
    (mul_le_mul_of_nonneg_right hi hc)
  have h2 := (mul_le_mul_of_nonneg_left right (mul_nonneg p_pos.le hβ)).trans
    (mul_le_mul_of_nonneg_right hj hd)
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ (μ-1)/2 by linarith)
  have h4 := congrArg ((P:ℝ) * ·) eq
  simp only [sub_det,add_det,smul_det] at h4 h1 h2 ⊢
  linarith only [h1,h2,h3,h4]

namespace Polygon

variable {g : Polygon} {r : RealPolygon} {z : Dev}

theorem line_support {p : ℂ} (hp : r.support g.n p) {i : ℕ} (hi : i < g.n) (t : ℝ) :
    det (p - (r.point i + t • r.edge i)) (r.edge i) ≤ r.cap i := by
  simpa only [sub_det,add_det,smul_det,det_self,mul_zero,add_zero] using hp i hi

theorem Represents.ends (h : g.Represents r z) (legal : r.Legal g.n)
    {xh : Vec} {X p : ℂ} (hx : xh.Has z ((1/2:ℝ) • X))
    {μ : ℝ} (hμ : 1 ≤ μ) (hp : r.support g.n p) (hq : r.support g.n (p+(μ/2) • X))
    {l j : ℕ} (hl : l < g.n) (hj : j < g.n) {σ s t : ℤ}
    (ok : (g.ends xh σ l j s t).ok = true) :
    ∃ a : ℝ, (g.ends xh σ l j s t).correction.Has z a ∧
      det X p * ((σ:ℝ)*P) + (μ-1)/2 * (g.ends xh σ l j s t).twiceC ≤
        a + r.value g.n (g.ends xh σ l j s t).col := by
  have hX : (xh.mul 2).Has z X := by
    simpa only [smul_smul,Int.cast_ofNat,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
      using hx.mul 2
  have hZ : ((xh.mul 2).mul (-σ)).Has z ((-(σ:ℝ)) • X) := by
    simpa only [Int.cast_neg] using hX.mul (-σ)
  obtain ⟨α,β,hα,hβ,eq,ha,hb⟩ :=
    cone_ok h.cube hZ (h.edge l hl) (h.edge j hj) ok
  have hA := h.line l hl s
  have hB := h.line j hj t
  have hW := (Form.of_cross hX hA h.cube).mul (σ * P)
  rw [Int.cast_mul] at hW
  have hF := Form.of_cross ((hB.sub hA).sub hx) (h.edge j hj) h.cube
  have hC := Form.of_cross hX (h.edge j hj) h.cube
  have hc := min_product hb (mul_nonneg p_pos.le hβ) (hC.lower h.cube)
  refine ⟨_,interpolate h.cube hW hF hb,?_⟩
  change _ ≤ _ + r.value g.n (fun k => entry l _ k + entry j _ k)
  rw [RealPolygon.value_add,RealPolygon.value_entry _ _ hl,RealPolygon.value_entry _ _ hj]
  exact project_ends (legal.cap l hl) (legal.cap j hj) hα hβ ha.2 hb.2
    (line_support hp hl ((s:ℝ)/G)) (line_support hq hj ((t:ℝ)/G)) eq hμ hc

end Polygon
end
end Pessimal.Cert
