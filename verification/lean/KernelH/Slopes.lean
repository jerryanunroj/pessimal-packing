module

public import KernelH.Interpolation

@[expose] public section
namespace Heptagon.ShortEdge
noncomputable section
open Real Set

/-- A side and the angle opposite to it. The sign is positive precisely
    when the chosen normal comes from the negative of the second copy. -/
structure Pose where
  g : Bool
  z : ℝ
  x : ℝ

def sg (g : Bool) : ℝ := if g then 1 else -1
def bit (b : Bool) : ℝ := if b then 1 else 0

def clip (x : ℝ) := max (-(1/2)) (min x (1/2))
def τ (g : Bool) (z y : ℝ) := sg g*y/v-z
def short (g : Bool) (z y : ℝ) := C*v*w z*(clip (τ g z y)-z/4)

theorem sg_sq (g : Bool) : sg g^2 = 1 := by cases g <;> norm_num [sg]
theorem abs_sg (g : Bool) : |sg g| = 1 := by cases g <;> norm_num [sg]
theorem sg_not (g : Bool) : sg (!g) = -sg g := by cases g <;> norm_num [sg]

theorem clip_bounds (x : ℝ) : |clip x| ≤ 1/2 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_neg (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  rcases le_total x (-(1/2)) with h|h
  · rw [min_eq_right (by linarith : (1:ℝ)/2 ≤ -x),max_eq_right (by norm_num),
      min_eq_left (by linarith : x ≤ 1/2),max_eq_left h]
    ring
  rcases le_total x (1/2) with h'|h'
  · rw [min_eq_left (by linarith : -x ≤ 1/2),max_eq_right (by linarith),
      min_eq_left h',max_eq_right h]
  rw [min_eq_left (by linarith : -x ≤ 1/2),max_eq_left (by linarith),
      min_eq_right h',max_eq_right (by norm_num)]

theorem short_rev (g : Bool) (z y : ℝ) : short (!g) (-z) y = -short g z y := by
  rw [short,short,τ,sg_not,show -sg g*y/v - -z = -τ g z y by unfold τ; ring,
    clip_neg,w,w,abs_neg]
  ring

theorem short_flip (g : Bool) (z y : ℝ) : short (!g) z (-y) = short g z y := by
  rw [short,short,τ,sg_not,neg_mul_neg]
  rfl

/-- A choice of slope at a fixed orientation. The correction on the line
    of contacts is bounded below by an affine function k*y+f. -/
structure Fit where
  p : Pose
  ρ : ℝ
  b : Bool

namespace Fit
def act (a : Fit) := bit a.b * a.ρ
def k (a : Fit) := C*sg a.p.g*a.act
def f (a : Fit) := C*v*(w a.p.z*(1/2-bit a.b-a.p.z/4)+a.act*(1/2-a.p.z))
def D (a : Fit) := height a.p.z - 2*a.k
def U (a : Fit) := height a.p.z + 2*a.k

def lowD (a : Fit) := H (w a.p.z) - 2*a.k
def lowU (a : Fit) := H (w a.p.z) + 2*a.k

def valid (a : Fit) := |a.p.z| ≤ 1 ∧ 0 ≤ a.ρ ∧ a.ρ ≤ w a.p.z
def angles (a : Fit) := 0 < a.p.x ∧ a.p.x < 7
def span (a : Fit) (n : ℕ) :=
  n ≤ 4 ∧ a.p.x - n ∈ Icc (0:ℝ) 1
def singular (a b c : Fit) := b.ρ = 0 ∧ |w b.p.z - w c.p.z| ≤ a.p.x - c.ρ

theorem lower (p : Pose) (ρ : ℝ) (hr : 0 ≤ ρ) (hw : ρ ≤ w p.z) (y : ℝ) :
    ∃ b, (Fit.mk p ρ b).k * y + (Fit.mk p ρ b).f ≤ short p.g p.z y := by
  have hv := v_pos
  have hp := C_pos
  have hcv := mul_nonneg hp.le hv.le
  rcases le_total (1/2) (τ p.g p.z y) with hu|hu
  · refine ⟨false,?_⟩
    simp only [short,clip,min_eq_right hu,max_eq_right (by norm_num : -(1/2:ℝ) ≤ 1/2),
      k,f,act,bit,Bool.false_eq_true,ite_false]
    exact le_of_eq (by ring)
  refine ⟨true,?_⟩
  let x := clip (τ p.g p.z y)
  have h1 := mul_le_mul_of_nonneg_left
    (show τ p.g p.z y ≤ x by unfold x clip; rw [min_eq_left hu]; exact le_max_right _ _) hr
  have h2 := mul_le_mul_of_nonneg_left (show -(1/2) ≤ x from le_max_left _ _) (sub_nonneg.mpr hw)
  have h3 := mul_le_mul_of_nonneg_left
    (show ρ*τ p.g p.z y-(w p.z-ρ)/2 ≤ w p.z*x by linarith) hcv
  have ht : τ p.g p.z y*v = sg p.g*y - p.z*v := by unfold τ; field_simp
  have he := congrArg (fun a => C*ρ*a) ht
  simp only [short,k,f,act,bit,ite_true]
  unfold x at h3
  linarith only [h3,he]

theorem valid.act_range {a : Fit} (h : a.valid) : 0 ≤ a.act ∧ a.act ≤ a.ρ := by
  unfold act bit
  split
  · simpa using h.2.1
  simp [h.2.1]

theorem valid.abs_k {a : Fit} (h : a.valid) : |a.k| = C*a.act := by
  rw [k,abs_mul,abs_mul,abs_sg,abs_of_pos C_pos,abs_of_nonneg h.act_range.1,mul_one]

theorem valid.k_bound {a : Fit} (h : a.valid) : |a.k| ≤ C := by
  rw [h.abs_k]
  exact mul_le_of_le_one_right C_pos.le
    (h.act_range.2.trans (h.2.2.trans (w_mem h.1).2))

theorem valid.ranges {a : Fit} (h : a.valid) :
    m ≤ H (w a.p.z) ∧ H (w a.p.z) ≤ height a.p.z ∧
    height a.p.z ≤ H (w a.p.z)+Δ (w a.p.z) ∧ H (w a.p.z)+Δ (w a.p.z) ≤ d := by
  have hw := w_mem h.1
  have ht := H_bounds hw
  rw [height_eq]
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (by linarith [η_bounds.1] : 0 ≤ η) hw.1)).trans ht.1,
    ht.2⟩

theorem valid.lowD_pos {a : Fit} (h : a.valid) : 0 < a.lowD := by
  unfold lowD
  linarith [h.ranges.1,(abs_le.mp h.k_bound).2,C_bounds.2,m_lo]

theorem valid.lowU_pos {a : Fit} (h : a.valid) : 0 < a.lowU := by
  unfold lowU
  linarith [h.ranges.1,(abs_le.mp h.k_bound).1,C_bounds.2,m_lo]

def Rbound (b c : Fit) := (b.lowD-c.lowU)^2 +
  (Δ (w b.p.z) + Δ (w c.p.z))*(2*η+4*C*(b.act+c.act))

theorem diff_square {b c : Fit} (hb : b.valid) (hc : c.valid) :
    (b.D-c.U)^2 ≤ Rbound b c := by
  obtain ⟨b1,b2,b3,b4⟩ := hb.ranges
  obtain ⟨c1,c2,c3,c4⟩ := hc.ranges
  have hb' := abs_le.mp hb.abs_k.le
  have hc' := abs_le.mp hc.abs_k.le
  have hd : d = m+η := by unfold d m η; ring
  have h1 : |(b.D-c.U)-(b.lowD-c.lowU)| ≤ Δ (w b.p.z)+Δ (w c.p.z) := by
    unfold D U lowD lowU
    rw [abs_le]
    constructor <;> linarith
  have h2 : |(b.D-c.U)+(b.lowD-c.lowU)| ≤ 2*η+4*C*(b.act+c.act) := by
    unfold D U lowD lowU
    rw [abs_le]
    constructor <;> linarith
  have h := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  rw [← abs_mul] at h
  unfold Rbound
  linarith only [(le_abs_self _).trans h]

theorem singular.bound {a b c : Fit} (h : singular a b c) (ha : a.angles)
    (hb : b.valid) (hc : c.valid) :
    L a.p.x * (b.D-c.U)^2 ≤ (2/t)*(β^2*(a.p.x-c.ρ)+4*C^2*c.act) := by
  have hp := C_pos
  have hv : 0 ≤ β := by linarith [β_bounds.1]
  have hpos := ha.1
  have hc0 := hc.2.1
  have hs := (abs_nonneg _).trans h.2
  have hb0 : b.k = 0 := by simp [k,act,h.1]
  have hh : |height b.p.z-height c.p.z| ≤ β*(a.p.x-c.ρ) := by
    rw [height_eq,height_eq]
    exact (hfun_Lipschitz (w_mem hb.1) (w_mem hc.1)).trans (mul_le_mul_of_nonneg_left h.2 hv)
  have hr : |b.D-c.U| ≤ β*(a.p.x-c.ρ)+2*C*c.act := by
    have hka := abs_le.mp hc.abs_k.le
    unfold D U
    rw [hb0,abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have diff : (b.D-c.U)^2 ≤ a.p.x*(β^2*(a.p.x-c.ρ)+4*C^2*c.act) := by
    have hx := mul_nonneg hs hc0
    have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at hr'
    unfold act bit at hr' ⊢
    split at hr'
    next e => rw [ite_eq_left e]; linarith only [hr',mul_nonneg hx (sq_nonneg (β-2*C))]
    next e => rw [ite_eq_right e]; linarith only [hr',mul_nonneg hx (sq_nonneg β)]
  calc
    _ ≤ 2/(t*a.p.x)*(b.D-c.U)^2 := mul_le_mul_of_nonneg_right
      (L_upper ha.1 ha.2) (sq_nonneg _)
    _ ≤ 2/(t*a.p.x)*(a.p.x*(β^2*(a.p.x-c.ρ)+4*C^2*c.act)) :=
      mul_le_mul_of_nonneg_left diff (by have := t_pos; positivity)
    _ = _ := by have := t_pos; field_simp

/-- Vertex term in sixteen times the minimum excess. -/
def corner (a b c : Fit) :=
  T a.p.x * (b.D+c.U)^2 - L a.p.x * (b.D-c.U)^2

def below (a b c : Fit) (n : ℕ) :=
  Tlo n (a.p.x-n)*(b.lowD+c.lowU)^2 -
  if n = 0 then (2/t)*(β^2*(a.p.x-c.ρ)+4*C^2*c.act)
  else Lhi n (a.p.x-n)*Rbound b c

theorem below_le {a b c : Fit} {n : ℕ} (ha : a.angles) (hb : b.valid) (hc : c.valid)
    (hn : a.span n) (hs : n = 0 → singular a b c) :
    below a b c n ≤ corner a b c := by
  have nx : (n:ℝ) ≤ 4 := by exact_mod_cast hn.1
  have lo := Tlo_le (Nat.cast_nonneg n) (by linarith) hn.2
  rw [add_sub_cancel] at lo
  unfold below corner
  apply sub_le_sub
  · apply mul_le_mul lo _ (sq_nonneg _) (T_pos ha.1 ha.2).le
    apply pow_le_pow_left₀ (add_pos hb.lowD_pos hc.lowU_pos).le
    unfold lowD lowU D U
    linarith [hb.ranges.2.1,hc.ranges.2.1]
  split
  next h => exact (hs h).bound ha hb hc
  next h =>
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hi := le_Lhi h1 (by linarith) hn.2
    rw [add_sub_cancel] at hi
    exact mul_le_mul hi (diff_square hb hc) (sq_nonneg _) ((L_pos ha.1 ha.2).le.trans hi)

def excess (a b c : Fit) := 16*(a.f+b.f+c.f-critical) +
  corner a b c + corner b c a + corner c a b

def lowerPoly (a b c : Fit) (n₀ n₁ n₂ : ℕ) :=
  16*(a.f+b.f+c.f-critical) + below a b c n₀ + below b c a n₁ + below c a b n₂

/-- The model with the equal-phase edge first. -/
def base (a b c : Fit) :=
  a.p.z = 0 ∧ |b.p.z| = 1 ∧ |c.p.z| = 1 ∧
  a.p.x = 2 ∧ b.p.x = (if a.p.g then 3 else 2) ∧ c.p.x = (if a.p.g then 2 else 3) ∧
  a.act = 1 ∧ b.act = 0 ∧ c.act = 0

def model (a b c : Fit) := base a b c ∨ base b c a ∨ base c a b

theorem excess_rot (a b c : Fit) : excess b c a = excess a b c := by unfold excess; ring

end Fit

def Cert (p q r : Pose) :=
  ∃ a b c : ℝ, (0 ≤ a ∧ a ≤ w p.z) ∧ (0 ≤ b ∧ b ≤ w q.z) ∧ (0 ≤ c ∧ c ≤ w r.z) ∧
    ∀ i j k : Bool, 0 ≤ Fit.excess ⟨p,a,i⟩ ⟨q,b,j⟩ ⟨r,c,k⟩ ∧
      (Fit.excess ⟨p,a,i⟩ ⟨q,b,j⟩ ⟨r,c,k⟩ ≤ 0 → Fit.model ⟨p,a,i⟩ ⟨q,b,j⟩ ⟨r,c,k⟩)

end
end Heptagon.ShortEdge
