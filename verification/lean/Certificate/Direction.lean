module
public import Certificate.Endpoints

@[expose] public section

namespace Pessimal.Cert
noncomputable section

/-- The estimate for a single cap uses the two edges on either side. -/
theorem upper_price {c w x y : ℝ} {W l r : ℤ}
    (hw : 0 < W) (hb : (W:ℝ) ≤ w)
    (hl : x ≤ (l:ℝ)) (hr : y ≤ (r:ℝ))
    (hc : c*w ≤ max 0 x * max 0 y) (h0 : 0 ≤ c) :
    (P:ℝ)*P*c ≤ (up (P*P*max 0 l*max 0 r) W : ℝ) := by
  have ht : max 0 x * max 0 y ≤ ((max 0 l : ℤ):ℝ) * (↑(max 0 r : ℤ):ℝ) := by
    rw [Int.cast_max,Int.cast_max,Int.cast_zero]
    exact mul_le_mul (max_le_max le_rfl hl) (max_le_max le_rfl hr) (le_max_left _ _) (le_max_left _ _)
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<W by exact_mod_cast hw)).mp
  apply le_trans _ (mul_up _ hw)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_mul]
  have hx := (mul_le_mul_of_nonneg_left hb h0).trans (hc.trans ht)
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg p_pos.le p_pos.le)]

/-- The price of a longer parallel chord. -/
theorem direction_price {w d : ℝ} {W D t : ℤ} (hW : 0 < W)
    (hw : (W:ℝ) ≤ w) (hd : d ≤ (D:ℝ)) :
    let p := up (max 0 (4*P*U*D-t)) (2*W)
    0 ≤ (p:ℝ) ∧ 4*P*((U:ℝ)*d) - t ≤ 2*p*w := by
  intro p
  have hw' : (0:ℤ) < 2*W := by omega
  let a := max 0 (4*P*U*D-t)
  have ha : (0:ℝ) ≤ a := by simp [a]
  have hp : 0 ≤ (p:ℝ) := up_nonneg ha hw'
  refine ⟨hp,?_⟩
  have h1 : (a:ℝ) ≤ (p:ℝ) * (2*w) :=
    up_ge ha le_rfl hw' (by rw [Int.cast_mul,Int.cast_ofNat]; linarith)
  have h2 : (↑(4*P*U*D-t:ℤ):ℝ) ≤ (a:ℝ) := by
    exact_mod_cast (le_max_right 0 (4*P*U*D-t))
  push_cast at h2
  have h3 := mul_le_mul_of_nonneg_left hd (mul_nonneg p_pos.le u_pos.le)
  linarith only [h1,h2,h3]

theorem direction_ineq {μ d x y t q a b f i j w p c u v : ℝ}
    (hm : 1 ≤ μ) (gain : 2*d*(2-μ) ≤ x-y)
    (l : x*P + (μ-1)/2*t ≤ a+i) (r : y*(-(P:ℝ)) + (μ-1)/2*q ≤ b+j)
    (exc : d*(-(2*(P:ℝ)))+(a+b) ≤ f)
    (charge : 4*P*d-(t+q) ≤ 2*p*w)
    (stretch : p*(P*((μ-1)*w)) ≤ p*(P*c+u+v)) :
    -(P*f+p*v) ≤ P*(i+j+p*c)+p*u := by
  have h1 := mul_le_mul_of_nonneg_left gain p_pos.le
  have h2 := mul_le_mul_of_nonneg_left charge (sub_nonneg.mpr hm)
  have h3 : 0 ≤ f+i+j+p*((μ-1)*w) := by linarith only [h1,h2,l,r,exc]
  linarith only [stretch,mul_nonneg p_pos.le h3]

namespace Polygon
variable {g : Polygon} {r : RealPolygon} {z : Dev}

theorem Represents.upper (h : g.Represents r z) (legal : r.Legal g.n)
    {i : ℕ} (hi : i < g.n) (ok : (g.upper i).ok = true) :
    ((g.upper i).score:ℝ) ≤ r.value g.n (g.upper i).col := by
  have ha := h.edge _ (g.prev_lt i)
  have hb := h.edge i hi
  have hc := h.edge _ (g.next_lt i)
  have hd := (Form.of_cross ha hc h.cube).lower h.cube
  have hl := (Form.of_cross ha hb h.cube).upper h.cube
  have hr := (Form.of_cross hb hc h.cube).upper h.cube
  simp only [Polygon.upper,decide_eq_true_eq] at ok
  have hw : 0 < det (r.edge (g.prev i)) (r.edge (g.next i)) :=
    lt_of_lt_of_le (by exact_mod_cast ok) hd
  have hp := upper_price ok hd hl hr (legal.single i hi hw) (legal.cap i hi)
  dsimp only [Polygon.upper]
  rw [RealPolygon.value_entry _ _ hi,Int.cast_neg, Int.cast_neg,Int.cast_mul,neg_mul]
  exact neg_le_neg hp


structure Admissible (g : Polygon) (h : Hint) : Prop where
  i : h.i < g.n
  k : h.k < g.n
  l : h.l < g.n
  r : h.r < g.n
  u : h.u < g.n
  v : h.v < g.n
  a : h.a < g.n
  b : h.b < g.n
  t : (h.t:ℝ)/G ∈ Set.Icc (0:ℝ) 1

theorem decode_ok (g : Polygon) (w : ℕ) : g.Admissible (decode g w) := by
  refine ⟨g.idx_lt _,g.idx_lt _,g.idx_lt _,g.idx_lt _,g.idx_lt _,g.idx_lt _,
    g.idx_lt _,g.idx_lt _,?_⟩
  let v := digit w (2^104) 4294967296
  have hn : (0:ℤ) ≤ (decode g w).t := Int.natCast_nonneg _
  have hu : (decode g w).t ≤ G := by
    change (↑(Nat.min 8192 v):ℤ) ≤ ↑(8192:ℕ)
    exact_mod_cast Nat.min_le_left 8192 v
  exact ⟨div_nonneg (by exact_mod_cast hn) g_pos.le,
    (div_le_one g_pos).mpr (by exact_mod_cast hu)⟩

theorem Represents.direction (h : g.Represents r z) (legal : r.Legal g.n)
    {s : Hint} (valid : g.Admissible s) (ok : (g.direction s).ok = true) :
    ((g.direction s).score:ℝ) ≤ r.value g.n (g.direction s).col := by
  let X := g.halfX s.i s.k s.t
  let x := r.test s.i s.k ((s.t:ℝ)/G)
  let W := (Form.cross (X.mul 2) (g.e s.i)).lo
  let l := g.ends X 1 s.l s.r s.f0 s.f1
  let t := g.ends X (-1) s.u s.v s.f2 s.f3
  let excess := (Form.exactLin (g.D.mul (-(2*P*U)))).add (l.correction.add t.correction)
  let price := up (max 0 (4*P*U*g.D.range.hi-(l.twiceC+t.twiceC))) (2*W)
  let q := g.ray s price
  change (decide (0 < W) && l.ok && t.ok && q.ok) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hw,hl⟩,ht⟩,hq⟩ := ok
  have hxh : X.Has z ((1/2:ℝ) • x) := h.test _ valid.i _ valid.k _
  have hx : (X.mul 2).Has z x := by
    simpa only [smul_smul,Int.cast_ofNat,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
      using hxh.mul 2
  have hd : (W:ℝ) ≤ det x (r.edge s.i) :=
    (Form.of_cross hx (h.edge _ valid.i) h.cube).lower h.cube
  have hp := direction_price (t:=l.twiceC+t.twiceC) hw hd (h.height.range h.cube).2
  have price0 : 0 ≤ (price:ℝ) := hp.1
  have charge : 4*P*r.target-((l.twiceC:ℝ)+t.twiceC) ≤ 2*price*det x (r.edge s.i) := by
    rw [← Int.cast_add]
    exact hp.2
  have hw' : 0 < det x (r.edge s.i) := lt_of_lt_of_le (by exact_mod_cast hw) hd
  obtain ⟨μ,y₁,y₂,y,hμ,h₁,k₁,h₂,k₂,hy,ky,gain⟩ :=
    legal.chords _ valid.i _ valid.k _ valid.t hw'
  have hs := h.stretch legal valid.i valid.k valid.a valid.b hy ky price0 hq
  obtain ⟨a,ha,ea⟩ := h.ends legal hxh hμ h₁ k₁ valid.l valid.r hl
  obtain ⟨b,hb,eb⟩ := h.ends legal hxh hμ h₂ k₂ valid.u valid.v ht
  have hf : r.target*(-(2*(P:ℝ)))+(a+b) ≤ (excess.hi:ℝ) := by
    have hh : excess.Has z (r.height * (↑(-(2*P*U):ℤ):ℝ) + (a+b)) :=
      (Form.from_lin (h.height.mul (-(2*P*U)))).add (ha.add hb)
    have hu := hh.upper h.cube
    push_cast at hu
    unfold RealPolygon.target
    linarith only [hu]
  simp only [Int.cast_one, Int.cast_neg,one_mul,neg_mul] at ea eb
  rw [det_sub] at gain
  change (↑(-(P*excess.hi+price*q.cost)):ℝ) ≤
    r.value g.n (fun j => P*(l.col j + t.col j + entry s.i price j) + price*q.col j)
  rw [Int.cast_neg, Int.cast_add,Int.cast_mul,Int.cast_mul,RealPolygon.value_add,
    RealPolygon.value_mul,RealPolygon.value_mul,RealPolygon.value_add,
    RealPolygon.value_add,RealPolygon.value_entry _ _ valid.i]
  exact direction_ineq hμ gain ea eb hf charge hs

theorem Represents.row (h : g.Represents r z) (legal : r.Legal g.n)
    {w : ℕ} (ok : (readRow g w).ok = true) :
    ((readRow g w).score:ℝ) ≤ r.value g.n (readRow g w).col := by
  unfold readRow at *
  cases ht : Nat.beq (Nat.mod w 256) 2 with
  | true =>
    rw [ht] at ok
    exact h.upper legal (g.idx_lt _) ok
  | false =>
    rw [ht] at ok
    exact h.direction legal (decode_ok _ _) ok

end Polygon
end
end Pessimal.Cert
