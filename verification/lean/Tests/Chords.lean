module

public import Tests.Projection

@[expose] public section

/- Longest chords, extremal half-length chords and their two endpoint tests. -/
namespace Pessimal.Tests
noncomputable section
open Set Cert

variable {ι : Type*} {K : Set ℂ} {P E : ι → ℂ} {d : ι → ℝ}
variable {X Z : ℂ} {D μ σ : ℝ}

/-- Formula (need) with attainment of F and maximality of the chord scale.
The central symmetral is (K - K)/2. -/
theorem need (hK : Body K) (hc : ChordBound K D) (hD : 0 ≤ D) {p : ℂ}
    (hx : Seg K X p) (h0 : X ≠ 0) :
    ∃ (μ : ℝ) (y z a : ℂ), 1 ≤ μ ∧ (μ/2) • X ∈ frontier (sym K) ∧
      Seg K (μ • X) a ∧ (∀ (t : ℝ) (b : ℂ), Seg K (t • X) b → t ≤ μ) ∧
      Seg K ((μ/2) • X) y ∧ Seg K ((μ/2) • X) z ∧
      det X (y-z) = 2/μ * F K ((μ/2) • X) ∧
      2*D/μ ≤ 2/μ * F K ((μ/2) • X) ∧ 2*D*(2-μ) ≤ 2*D/μ := by
  let x := (1/2:ℝ) • X
  have h2 : 2*x = X := by simp only [x,Complex.real_smul]; push_cast; ring
  have hne : x ≠ 0 := by rintro ex; exact h0 (h2.symm.trans (by rw [ex,mul_zero]))
  have hm : x ∈ sym K := ⟨_,hx.2,_,hx.1,by rw [add_sub_cancel_left,h2]⟩
  let μ := (gauge (sym K) x)⁻¹
  have hμ : 1 ≤ μ := (one_le_inv₀ (hK.sym_gauge_pos hne)).mpr (gauge_le_one_of_mem hm)
  have hmpos : 0 < μ := zero_lt_one.trans_le hμ
  have hj : μ • x ∈ frontier (sym K) := hK.sym_radial hne
  obtain ⟨b,hb,a,ha,e⟩ := hK.sym_closed.frontier_subset hj
  have he (t : ℝ) : 2*(t • x) = t • X := by
    rw [← h2,Complex.real_smul,Complex.real_smul]
    ring
  rw [he] at e
  have hw : μ • x = (μ/2) • X := by dsimp only [x]; rw [smul_smul,mul_one_div]
  rw [hw] at hj
  obtain ⟨y,z,hy,hz,hf⟩ := hK.exists_F (hK.sym_closed.frontier_subset hj)
  refine ⟨μ,y,z,a,hμ,hj,⟨ha,by rwa [← e,add_sub_cancel]⟩,?_,hy,hz,?_,?_,?_⟩
  · intro t v hv
    rcases le_total t 0 with ht | ht
    · exact ht.trans hmpos.le
    have hw' : t • x ∈ sym K := ⟨_,hv.2,_,hv.1,by rw [add_sub_cancel_left,he]⟩
    have hg := gauge_le_one_of_mem hw'
    rw [gauge_smul_of_nonneg ht, smul_eq_mul] at hg
    dsimp only [μ]
    rwa [← one_div,le_div_iff₀ (hK.sym_gauge_pos hne)]
  · rw [← hf,smul_det]
    field_simp
  · have hd := ((hK.chordBound_iff.mp hc).trans (hK.delta_le_F hj))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hmpos.le
  · rw [le_div_iff₀ hmpos]
    linarith only [mul_nonneg hD (sq_nonneg (μ-1))]

/-- Two edges, their weights and a choice of reference points. -/
structure Pair (ι : Type*) where
  l : ι
  r : ι
  α : ℝ
  β : ℝ
  A : ℂ
  B : ℂ

namespace Pair

structure Fits (u : Pair ι) (P E : ι → ℂ) (X : ℂ) (σ : ℝ) : Prop where
  left : 0 ≤ u.α
  right : 0 ≤ u.β
  lineA : det (u.A - P u.l) (E u.l) = 0
  lineB : det (u.B - P u.r) (E u.r) = 0
  cone : u.α • E u.l + u.β • E u.r = (-σ) • X

def L (u : Pair ι) (E : ι → ℂ) (X : ℂ) (σ : ℝ) : ℝ :=
  σ * det X u.A + u.β * det (u.B - u.A - (1/2 : ℝ) • X) (E u.r)

def C (u : Pair ι) (E : ι → ℂ) (X : ℂ) : ℝ := u.β / 2 * det X (E u.r)

def charge (u : Pair ι) (d : ι → ℝ) : ℝ := u.α * d u.l + u.β * d u.r

variable {u : Pair ι}

theorem Fits.component (hu : u.Fits P E X σ) (z : ℂ) :
    u.α * det z (E u.l) + u.β * det z (E u.r) = σ * det X z := by
  have h := congrArg (det z) hu.cone
  rw [det_add,det_smul,det_smul,det_smul,det_swap z X,neg_mul_neg] at h
  exact h

/-- The formula for L does not depend on either chosen point on the two lines. -/
theorem Fits.invariant (hu : u.Fits P E X σ) :
    u.L E X σ = u.α * det (P u.l) (E u.l) + u.β * det (P u.r) (E u.r) - u.C E X := by
  have ha := hu.lineA
  have hb := hu.lineB
  rw [sub_det,sub_eq_zero] at ha hb
  rw [L,C,sub_det,sub_det,smul_det,← hu.component,ha,hb]
  ring

/-- Formula (ends). The sign may in fact be an arbitrary real scalar. -/
theorem Fits.ends (hu : u.Fits P E X σ) (hs : Supports K P E d)
    (hz : Seg K ((μ/2) • X) Z) :
    σ * det X Z ≤ u.L E X σ - (μ-1) * u.C E X + u.charge d := by
  have hl := hs u.l _ hz.1
  have hr := hs u.r _ hz.2
  rw [sub_det] at hl
  rw [sub_det,add_det,smul_det] at hr
  rw [← hu.component, hu.invariant, C, charge]
  linarith only [mul_le_mul_of_nonneg_left hl hu.left,mul_le_mul_of_nonneg_left hr hu.right]

end Pair
end
end Pessimal.Tests
