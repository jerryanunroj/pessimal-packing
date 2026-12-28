module

public import Packing.WeightedStability
public import Packing.Heptagon
public import Packing.Local
public import Near.Estimate
public import Near.Combine

@[expose] public section

/- The local theorem for arbitrary convex bodies, using the normalized
seven-point comparison and the weighted second-order test. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric Heptagon

theorem nominal_knots : 0 < a ∧ a < b ∧ b < 1/2 := by
  unfold a b c
  exact ⟨by linarith [u2_bounds.2],by linarith [u2_bounds.1],by linarith [u2_bounds.2]⟩

theorem density_positive : 0 < density := by
  rw [← density_eq]
  exact div_pos polygon_area_pos (mul_pos two_pos critical_pos)

theorem no_bad_sequence {M : ℕ → Shape} {K : ℕ → Set ℂ} (h : Nearby m density M K) :
    False := by
  obtain ⟨g,hg,htr⟩ := h.traces ordered nominal_knots lines norm
  have hsmall : ∀ᶠ n in atTop, ∀ i j, g n i j ≤ 1/100 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (((hg.apply_nhds i).apply_nhds j).eventually_lt_const
      (show (0:Heights) i j < 1/100 by norm_num)).mono (fun _ hn => hn.le)
  have hL : ∀ᶠ n in atTop, ∀ i, loss (M n) i + (∑ j, bonus (M n) (g n) a b j) ≤
      cost (M n) (g n) i :=
    eventually_all.mpr fun i => h.estimate htr density_positive norm ordered nominal_knots i
      (rigid i) (trial_ne i) (tilt_m i) (top_eq i) (bottom_eq i) (conditions i)
  have hf : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [h.bad,htr,hsmall,hL,h.tends.eventually weighted_stability]
      with n hb ht hs hl hw
    obtain ⟨W,hW,hn,he⟩ := hw hb.fixed0 hb.fixed2 hb.fixed5
    obtain ⟨hgz,hq⟩ := ht.combine hs hW hl hn
    have hK := ht.eq_hull hgz
    rw [he hq] at hK
    apply hb.nonaffine
    exact ⟨AffineEquiv.refl ℝ ℂ,by simp [hK]⟩
  exact hf.exists.choose_spec

theorem local_area :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → hausdorffDist K Seven.H < ε →
      area K ≤ 2*density*delta K → AffineCopy Seven.H K := by
  rw [← hull]
  by_contra! h
  obtain ⟨M,K,hM,hK,hB⟩ := normalize orient exposed density h
  exact no_bad_sequence (M := M) (K := K) ⟨hM,hK,hB⟩

theorem affine_area {K : Set ℂ} (h : AffineCopy Seven.H K) :
    area K = 2*density*delta K := by
  obtain ⟨e,rfl⟩ := h
  let f := e.linear.toContinuousLinearEquiv
  have hx : e '' Seven.H = (fun x => e 0+x) '' (f '' Seven.H) := by
    rw [image_image]
    congr 1
    funext x
    have h : e (x+0) = f x + e 0 := e.map_vadd 0 x
    rw [add_zero] at h
    exact h.trans (add_comm _ _)
  have ha : area (f '' Seven.H) = |det (f 1) (f Complex.I)| * area Seven.H :=
    area_linear_image f.toLinearEquiv Seven.H
  rw [hx,area_shift_image,(Seven.H_body.frame_image f).delta_translate,
    Seven.H_body.delta_linear_image,ha,Seven.H_area,Seven.delta_eq]
  have hρ := (div_eq_iff (mul_pos two_pos critical_pos).ne').mp density_eq
  rw [hρ]
  ring

end
end Pessimal.Near


namespace Pessimal.Seven
noncomputable section
open Metric Heptagon

/-- A neighborhood on which the explicit half-length construction
gives at least the regular-heptagon density, with equality exactly
for affine images. -/
theorem local_construction :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → hausdorffDist K H < ε →
      density ≤ Pessimal.area K/(2*delta K) ∧
      (Pessimal.area K/(2*delta K) = density ↔ AffineImage H K) := by
  obtain ⟨ε,hε,hs⟩ := Near.local_area
  refine ⟨ε,hε,?_⟩
  intro K hK hnear
  have hp : 0 < 2*delta K := mul_pos two_pos hK.delta_pos
  rw [le_div_iff₀ hp,div_eq_iff hp.ne',show density * (2 * delta K) = 2*density*delta K by ring]
  have he := hs K hK hnear
  have hi : AffineImage H K → Pessimal.area K = 2*density*delta K := Near.affine_area
  exact ⟨le_of_not_gt (fun hl => hl.ne (hi (he hl.le))),fun hh => he hh.le,hi⟩

theorem local_double_lattice :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → hausdorffDist K H < ε →
      dlDensity H ≤ dlDensity K ∧ (¬ AffineImage H K → dlDensity H < dlDensity K) := by
  obtain ⟨ε,hε,hs⟩ := local_construction
  refine ⟨ε,hε,?_⟩
  intro K hK hnear
  obtain ⟨h1,h2⟩ := hs K hK hnear
  rw [densities.2]
  exact ⟨h1.trans hK.delta_lower_bound,fun hn =>
    lt_of_lt_of_le (h1.lt_of_ne (fun he => hn (h2.mp he.symm))) hK.delta_lower_bound⟩

/-- The unrestricted local corollary. -/
theorem local_corollary :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → hausdorffDist K H < ε →
      packingDensity H ≤ packingDensity K ∧
      (¬ (∃ e : ℂ ≃ᵃ[ℝ] ℂ, e '' H = K) → packingDensity H < packingDensity K) := by
  obtain ⟨ε,hε,hs⟩ := local_double_lattice
  refine ⟨ε,hε,?_⟩
  intro K hK hnear
  obtain ⟨h1,h2⟩ := hs K hK hnear
  rw [densities.1,← densities.2]
  exact ⟨h1.trans hK.dlDensity_le,fun hn => (h2 hn).trans_le hK.dlDensity_le⟩

theorem local_packing : LocalPacking H := by
  obtain ⟨ε,hε,hs⟩ := local_corollary
  exact ⟨ε,hε,fun K hK h => hs K hK (by rwa [hausdorffDist_comm])⟩

end
end Pessimal.Seven

