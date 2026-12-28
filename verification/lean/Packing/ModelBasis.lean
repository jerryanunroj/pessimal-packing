module

public import Packing.ModelPrices
public import Packing.Angles
public import Universal.Frame
import Mathlib.Tactic.FinCases

@[expose] public section

/- Polynomial coordinates in the basis of the first two nominal vertices. -/
namespace Pessimal.Near.Basis7
noncomputable section
open Heptagon
open scoped ComplexConjugate

theorem cubic : c^3 = 1 + 2*c - c^2 := by
  unfold c
  linarith only [congrArg (fun x => (8*u^3+4*u^2-4*u-1)*x) u_cubic]

theorem u_eq : 2*u = c^2+c-1 := by
  unfold c
  linarith only [congrArg (fun x => (2*u+1)*x) u_cubic]

theorem density_eq : density = 2*(246*c^2+157*c-535)/97 := by
  unfold density c
  linarith only [congrArg (fun x => (2*u+1)*x) u_cubic]

theorem bounds : 12469796037174670/10000000000000000 < c ∧
    c < 12469796037174671/10000000000000000 := by
  have ha := (sq_lt_sq₀ (by norm_num) u_pos.le).mpr Seven.u_digits.1
  have hb := (sq_lt_sq₀ u_pos.le (by norm_num)).mpr Seven.u_digits.2
  unfold c
  constructor <;> linarith only [ha,hb]

theorem pair : 0 < det 1 (m 1) := by
  have h : 0 < det (m 0) (m 1) := (ordered 0).1
  rwa [m_zero] at h

def e : ℂ ≃L[ℝ] ℂ := frame 1 (m 1) pair.ne'

theorem e_apply (p : ℂ) : e p = p.re • (1:ℂ) + p.im • m 1 := rfl

theorem e_det (x y : ℂ) : det (e x) (e y) = 2*v*u * det x y := by
  unfold e
  rw [det_frame]
  have he : det 1 (m 1) = 2*v*u := by rw [m_one]; simp [det]
  rw [he]

theorem e_scalar (x y : ℂ) : scalar (e x) (e y) =
    x.re*y.re + x.im*y.im + c/2*(x.re*y.im+x.im*y.re) := by
  have he : (m 1).re * (m 1).re + (m 1).im*(m 1).im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,m_norm,one_pow]
  have hr : (m 1).re = c/2 := by rw [m_one]; unfold c; ring
  simp only [scalar,e_apply,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,Complex.one_re,Complex.one_im]
  linarith only [congrArg (fun z => x.im*y.im*z) he,
    congrArg (fun z => (x.re*y.im+x.im*y.re)*z) hr]

def xy (i : Fin 7) : ℂ :=
  match i with
  | 0 => ⟨1,0⟩
  | 1 => ⟨0,1⟩
  | 2 => ⟨-1,c⟩
  | 3 => ⟨-c,c^2-1⟩
  | 4 => ⟨1-c^2,1-c^2⟩
  | 5 => ⟨c^2-1,-c⟩
  | 6 => ⟨c,-1⟩

def step (z : ℂ) : ℂ := ⟨-z.im,z.re+c*z.im⟩

theorem step_xy (i : Fin 7) : xy (i+1) = step (xy i) := by
  fin_cases i
  all_goals apply Complex.ext
  all_goals norm_num [step,xy]
  all_goals linarith only [cubic]

theorem step_e (z : ℂ) : e (step z) = m 1 * e z := by
  have hc : m 1 + conj (m 1) = c := by
    rw [m_one]
    unfold c
    apply Complex.ext <;> simp only [Complex.add_re,Complex.conj_re,Complex.add_im,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  have hm : m 1 * conj (m 1) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,m_norm]
    simp
  change (-z.im) • (1:ℂ) + (z.re+c*z.im) • m 1 = _
  rw [e_apply]
  simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [← hc]
  linear_combination (z.im:ℂ) * hm

theorem e_xy (i : Fin 7) : e (xy i) = m i := by
  induction i using Fin.induction with
  | zero => rw [m_zero]; exact frame_one _
  | succ i ih =>
    have hs : ∀ j : Fin 6, j.succ = j.castSucc + 1 := by decide
    rw [hs,step_xy,step_e,ih,m_add,mul_comm]

end
end Pessimal.Near.Basis7

