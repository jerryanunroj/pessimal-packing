module

public import Tests.Chords

@[expose] public section

/- Exact inequalities for arbitrary finite edge systems. -/
namespace Pessimal.Tests
noncomputable section
open Set Cert

variable {ι : Type*} {K : Set ℂ} {P E : ι → ℂ} {d : ι → ℝ}
variable {i k : ι} {X y z a : ℂ} {D t μ : ℝ} {u v : Pair ι}

/-- Formula (longer), adding the bounds at the two half-length chords. -/
theorem longer (hs : Supports K P E d)
    (hu : u.Fits P E X 1) (hv : v.Fits P E X (-1))
    (hy : Seg K ((μ/2) • X) y) (hz : Seg K ((μ/2) • X) z)
    (hne : 2 * D * (2-μ) ≤ det X (y-z)) :
    2 * D - (u.L E X 1 + v.L E X (-1)) ≤
      u.charge d + v.charge d + (2 * D - (u.C E X + v.C E X)) * (μ-1) := by
  rw [det_sub] at hne
  linarith only [hne,hu.ends hs hy,hv.ends hs hz]

/-- Nonnegative multiplier on the longest-chord constraint. -/
def price (D C W : ℝ) : ℝ := max 0 (2 * D - C) / W

theorem price_nonneg {C W : ℝ} (hw : 0 < W) : 0 ≤ price D C W :=
  div_nonneg (le_max_left _ _) hw.le

theorem price_bound {C W : ℝ} (hw : 0 < W) : 2 * D - C ≤ price D C W * W := by
  rw [price,div_mul_cancel₀ _ hw.ne']
  exact le_max_right _ _

variable [Fintype ι] {q : ι → ℝ}

/-- Formula (stretch), applicable to any chord parallel to X. -/
theorem stretch (hs : Supports K P E d)
    (hX : X = P i + t • E i - P k) (ha : Seg K (μ • X) a)
    (hq : ∀ j, 0 ≤ q j) (hcone : ∑ j, q j • E j = -E i) :
    (μ-1) * det X (E i) ≤ d i + ∑ j, q j * (d j + gap P E k j) := by
  have hs' := projection hs Finset.univ id q (fun _ => 0) a (P k)
    (fun j _ => hq j) (fun _ _ => by simpa using ha.1)
  simp only [id_eq,sub_zero,hcone,det_neg,sub_det] at hs'
  have hi := hs i _ ha.2
  rw [sub_det,add_det,smul_det] at hi
  have he : det X (E i) = det (P i) (E i) - det (P k) (E i) := by
    rw [hX,sub_det,add_det,smul_det,det_self,mul_zero,add_zero]
  simp only [gap,sub_det]
  linarith only [hs',hi,he]

/-- Directional inequality (test) for an arbitrary family of oriented
edges and a segment starting at P k. Only one segment needs to be known
in K. The chosen weights and both pairs of reference points are real
geometric data, with no arithmetic or genericity restriction. -/
theorem direction_of_seg (hK : Body K) (hc : ChordBound K D) (hD : 0 ≤ D)
    (hs : Supports K P E d) (hX : X = P i + t • E i - P k) (hx : Seg K X (P k))
    (hw : 0 < det X (E i))
    (hu : u.Fits P E X 1) (hv : v.Fits P E X (-1))
    (hq : ∀ j, 0 ≤ q j) (hcone : ∑ j, q j • E j = -E i) :
    let p := price D (u.C E X + v.C E X) (det X (E i))
    2 * D - (u.L E X 1 + v.L E X (-1)) - p * (∑ j, q j * gap P E k j) ≤
      u.charge d + v.charge d + p * (d i + ∑ j, q j * d j) := by
  intro p
  have hn : X ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨μ,y,z,a,hμ,_,ha,_,hy,hz,he,hf,hg⟩ := need hK hc hD hx hn
  have h1 := longer hs hu hv hy hz ((hg.trans hf).trans_eq he.symm)
  have h2 := stretch hs hX ha hq hcone
  simp only [mul_add,Finset.sum_add_distrib] at h2
  have hp : 0 ≤ p := price_nonneg hw
  have h3 : 2 * D - (u.C E X + v.C E X) ≤ p * det X (E i) := price_bound hw
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hp,
    mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hμ)]

/-- Directional inequality (test) on any cyclic polygon in K. -/
theorem directional {n : ℕ} [NeZero n] {P : Fin n → ℂ} {d q : Fin n → ℝ}
    {i k : Fin n} {u v : Pair (Fin n)}
    (hK : Body K) (hc : ChordBound K D) (hD : 0 ≤ D)
    (hp : ∀ j, P j ∈ K) (hs : Supports K P (edge P) d)
    (ht : t ∈ Icc (0:ℝ) 1) (hX : X = P i + t • edge P i - P k)
    (hw : 0 < det X (edge P i))
    (hu : u.Fits P (edge P) X 1) (hv : v.Fits P (edge P) X (-1))
    (hq : ∀ j, 0 ≤ q j) (hcone : ∑ j, q j • edge P j = -edge P i) :
    let p := price D (u.C (edge P) X + v.C (edge P) X) (det X (edge P i))
    2 * D - (u.L (edge P) X 1 + v.L (edge P) X (-1)) -
        p * (∑ j, q j * gap P (edge P) k j) ≤
      u.charge d + v.charge d + p * (d i + ∑ j, q j * d j) := by
  apply direction_of_seg hK hc hD hs hX _ hw hu hv hq hcone
  refine ⟨hp k,?_⟩
  rw [hX, add_sub_cancel]
  exact hK.convex.add_smul_sub_mem (hp i) (hp (i+1)) ht

end
end Pessimal.Tests
