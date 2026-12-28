module

public import KernelH.Sensitivity.Model

@[expose] public section

/- Vary the factor of z in the clipped transfer. The slopes and the
quadratic terms of the area expression stay fixed. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Coeff Table

def shortAt (r : ℝ) (g : Bool) (z y : ℝ) := C*v*w z*(clip (τ g z y)-r*z)

def intercept (a : Fit) (r : ℝ) :=
  C*v*(w a.p.z*(1/2-bit a.b-r*a.p.z)+a.act*(1/2-a.p.z))

theorem short_quarter (g : Bool) (z y : ℝ) : shortAt (1/4) g z y = short g z y := by
  unfold shortAt short
  ring

theorem intercept_change (a : Fit) (r : ℝ) :
    intercept a r - a.f = -C*v*w a.p.z*a.p.z*(r-1/4) := by
  unfold intercept Fit.f
  ring

theorem lower_at (r : ℝ) (p : Pose) (ρ : ℝ) (hr : 0 ≤ ρ) (hw : ρ ≤ w p.z) (y : ℝ) :
    ∃ i, (Fit.mk p ρ i).k*y + intercept (Fit.mk p ρ i) r ≤ shortAt r p.g p.z y := by
  obtain ⟨i,h⟩ := Fit.lower p ρ hr hw y
  refine ⟨i,?_⟩
  have hδ := intercept_change (Fit.mk p ρ i) r
  have he : shortAt r p.g p.z y - short p.g p.z y = -C*v*w p.z*p.z*(r-1/4) := by
    unfold shortAt short
    ring
  dsimp only at hδ
  linarith only [h,hδ,he]

theorem affine_change (a b c : Datum) (s r α β γ : ℝ) :
    a.full b c s r α β γ - a.full b c s (1/4) α β γ =
      -16*C*v*(r-1/4)*(a.w*a.z+b.w*b.z+c.w*c.z)*s^5 := by
  unfold Datum.full Datum.aff
  ring

theorem transfer_change_333 (r a b c : ℝ) :
    transfer t333_0 r a b c - transfer t333_0 (1/4) a b c =
      32*C*v*(r-1/4)*(a*b+b*c+c*a)*(a+b+c)^5 := by
  simp only [transfer,affine_change,data_w,data_z]
  norm_num [t333_0,Node.wt]
  rw [show a * (-b + -c) + b * (-a + -c) + c * (-a + -b) = -2*(a*b+b*c+c*a) by ring]
  ring

theorem transfer_change_221 (r a b c : ℝ) :
    transfer t221_0 r a b c - transfer t221_0 (1/4) a b c =
      -32*C*v*(r-1/4)*(a*b+b*c+c*a)*(a+b+c)^5 := by
  simp only [transfer,affine_change,data_w,data_z]
  norm_num [t221_0,Node.wt]
  rw [show a*(b+c)+b*(a+c)+c*(a+b) = 2*(a*b+b*c+c*a) by ring]
  ring_nf
  simp

def mixed (a b c : ℝ) := (a*b+b*c+c*a)*(a+b+c)^5

private def mixedExpr : Expr 7 :=
  (Expr.a*Expr.b + Expr.b*Expr.c + Expr.c*Expr.a)*Line.S*Line.S*Line.S*Line.S*Line.S

private theorem mixed_eq : mixed = asForm mixedExpr := by
  funext a b c
  let s := a+b+c
  let t := a*b+b*c+c*a
  change t*s^5 = t*s*s*s*s*s
  ring

private def exactOne (s : Packet) (i : ℕ) : Bool :=
  s.bound < B && s.w = 0 && Packet.digit s.p i = 1 &&
    Packet.digit s.n i = 0 && Packet.digit s.e i = 0

private theorem exact_one {s : Expr 7} {i : ℕ} (h : exactOne s.pack i = true) :
    coeff (asForm s) i = 1 := by
  simp only [exactOne,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,hw⟩,hp⟩,hn⟩,he⟩ := h
  have hn' : s.pack.Near i (coeff (asForm s) i) := (of_packet s).2 hb i
  simpa only [Packet.Near,hw,hp,hn,he,pow_zero,mul_one,Nat.cast_one,Nat.cast_zero,
    add_zero,abs_nonpos_iff,sub_eq_zero] using hn'

theorem mixed_coeff : coeff mixed 6 = 1 ∧ coeff mixed 1 = 1 := by
  rw [mixed_eq]
  constructor <;> apply exact_one <;> decide +kernel

private theorem mixed_expansion : Expansion mixed (coeff mixed) := by
  rw [mixed_eq]
  exact (of_packet mixedExpr).1.expansion

theorem expansion_333 (r : ℝ) : Expansion (transfer t333_0 r)
    (fun i => coeff (asForm (quarter t333_0)) i + 32*C*v*(r-1/4)*coeff mixed i) := by
  have he : transfer t333_0 r = fun x y z =>
      asForm (quarter t333_0) x y z + 32*C*v*(r-1/4)*mixed x y z := by
    funext x y z
    have h := transfer_change_333 r x y z
    rw [transfer_quarter _ (by decide) (by decide) (by decide)] at h
    rw [sub_eq_iff_eq_add.mp h,add_comm,mixed,mul_assoc (32*C*v*(r-1/4))]
  rw [he]
  exact (of_packet _).1.expansion.add (mixed_expansion.scale _)

theorem expansion_221 (r : ℝ) : Expansion (transfer t221_0 r)
    (fun i => coeff (asForm (quarter t221_0)) i + -32*C*v*(r-1/4)*coeff mixed i) := by
  have he : transfer t221_0 r = fun x y z =>
      asForm (quarter t221_0) x y z + -32*C*v*(r-1/4)*mixed x y z := by
    funext x y z
    have h := transfer_change_221 r x y z
    rw [transfer_quarter _ (by decide) (by decide) (by decide)] at h
    rw [sub_eq_iff_eq_add.mp h,add_comm,mixed,mul_assoc (-32*C*v*(r-1/4))]
  rw [he]
  exact (of_packet _).1.expansion.add (mixed_expansion.scale _)

theorem transfer_333_coeff (r : ℝ) : coeff (transfer t333_0 r) 6 =
    coeff (transfer t333_0 (1/4)) 6 + 32*C*v*(r-1/4) := by
  rw [(expansion_333 r).coeff_eq,transfer_quarter _ (by decide) (by decide) (by decide)]
  simp only [mixed_coeff.1,mul_one]

theorem transfer_221_coeff (r : ℝ) : coeff (transfer t221_0 r) 1 =
    coeff (transfer t221_0 (1/4)) 1 - 32*C*v*(r-1/4) := by
  rw [(expansion_221 r).coeff_eq,transfer_quarter _ (by decide) (by decide) (by decide)]
  simp only [mixed_coeff.2,mul_one,neg_mul,sub_eq_add_neg]

theorem transfer_rate : 423/100 < 32*C*v := by
  have hl := mul_lt_mul_of_pos_right C_bounds.1 v_pos
  linarith only [hl,v_bounds.1]

theorem transfer_baseline :
    285124/1000000 < coeff (transfer t333_0 (1/4)) 6 ∧
    coeff (transfer t333_0 (1/4)) 6 < 285125/1000000 ∧
    60107/1000000 < coeff (transfer t221_0 (1/4)) 1 ∧
    coeff (transfer t221_0 (1/4)) 1 < 60108/1000000 := by
  rw [transfer_quarter t333_0 (by decide) (by decide) (by decide),
    transfer_quarter t221_0 (by decide) (by decide) (by decide)]
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := quarter_bounds
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem transfer_333_negative {r : ℝ} (hr : r ≤ 18/100) :
    coeff (transfer t333_0 r) 6 < 0 := by
  rw [transfer_333_coeff]
  have hc : 0 ≤ 32*C*v := by linarith only [transfer_rate]
  linarith only [transfer_baseline.2.1,transfer_rate,mul_le_mul_of_nonneg_left hr hc]

theorem transfer_221_negative {r : ℝ} (hr : 265/1000 ≤ r) :
    coeff (transfer t221_0 r) 1 < 0 := by
  rw [transfer_221_coeff]
  have hc : 0 ≤ 32*C*v := by linarith only [transfer_rate]
  linarith only [transfer_baseline.2.2.2,transfer_rate,mul_le_mul_of_nonneg_left hr hc]

/-- Nonnegativity of just the two displayed coefficients forces the
transfer parameter into the open interval (0.18,0.265). -/
theorem transfer_necessary {r : ℝ}
    (h₃ : 0 ≤ coeff (transfer t333_0 r) 6) (h₂ : 0 ≤ coeff (transfer t221_0 r) 1) :
    18/100 < r ∧ r < 265/1000 :=
  ⟨lt_of_not_ge fun hr => h₃.not_gt (transfer_333_negative hr),
    lt_of_not_ge fun hr => h₂.not_gt (transfer_221_negative hr)⟩

end
end Heptagon.ShortEdge.Sensitivity
