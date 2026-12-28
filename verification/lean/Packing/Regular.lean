module

public import Packing.Similarity
public import Packing.LocalResult

@[expose] public section

/- The statements without a position, orientation, or size convention. -/
namespace Pessimal.Seven
noncomputable section
open Set Metric
open Heptagon (density)

def IsRegularHeptagon (G : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ f : ℂ ≃ᵢ ℂ, f '' ((fun z => r • z) '' H) = G

variable {G K : Set ℂ} {e : Aff} {r : ℝ} {S : Set (Set ℂ)}

theorem isRegular_H : IsRegularHeptagon H :=
  ⟨1,one_pos,IsometryEquiv.refl ℂ,by
    change (fun x : ℂ => x) '' ((fun z : ℂ => (1:ℝ) • z) '' H) = H
    simp⟩

theorem IsRegularHeptagon.represent (h : IsRegularHeptagon G) :
    ∃ e : Aff, ∃ r : ℝ, Similar e r ∧ e '' H = G := by
  obtain ⟨s,hs,f,rfl⟩ := h
  obtain ⟨g,hg,hf⟩ := similarity_of_congruent_dilate hs f
  exact ⟨g,s,hg,by simp only [image_image,hf]⟩

theorem IsRegularHeptagon.body (h : IsRegularHeptagon G) : Body G := by
  obtain ⟨e,_,_,rfl⟩ := h.represent
  exact H_body.affine e

private theorem pullback (he : Similar e r) (hs : Family (e '' H) S) :
    Family H (mapCopies e.symm S) := by
  have hf := he.symm.family hs
  rwa [show e.symm '' (e '' H) = H from e.toEquiv.symm_image_image H] at hf

theorem IsRegularHeptagon.upper (h : IsRegularHeptagon G) (hs : Family G S) (c : ℝ → ℂ) :
    densityOf S c ≤ density := by
  obtain ⟨e,_,he,rfl⟩ := h.represent
  rw [← mapCopies_undo e S,he.density]
  exact Seven.upper (pullback he hs) _

theorem IsRegularHeptagon.densities (h : IsRegularHeptagon G) :
    packingDensity G = density ∧ dlDensity G = density := by
  have hd : dlDensity G = density := by
    obtain ⟨e,_,_,rfl⟩ := h.represent
    exact (H_body.affine_dlDensity e).trans Seven.densities.2
  refine ⟨le_antisymm ?_ (hd.symm.trans_le h.body.dlDensity_le),hd⟩
  obtain ⟨T,ht,hd'⟩ := h.body.deltaPacking
  unfold packingDensity
  refine csSup_le ⟨_,T,ht.family,hd' _⟩ ?_
  rintro _ ⟨S,hS,rfl⟩
  exact h.upper hS _

theorem unique_similar (he : Similar e r) (hs : Family (e '' H) S)
    (hp : ∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b)
    {c : ℝ → ℂ} (hd : densityOf S c = density) :
    ∃ f : ℂ ≃ᵢ ℂ, mapCopies f (mapCopies e articlePacking) = S := by
  rw [← mapCopies_undo e S,he.density] at hd
  have hper := (doublyPeriodic_iff.mpr hp).affine e.symm
  obtain ⟨g,hg⟩ := unique (pullback he hs) (doublyPeriodic_iff.mp hper) hd
  change mapCopies g articlePacking = _ at hg
  exact ⟨he.motion g,by rw [he.motion_copies,hg,mapCopies_undo]⟩

/-- Arbitrary positive circumradius and arbitrary plane isometry. The
periodic uniqueness implication allows moving observation centers. -/
theorem regular_heptagon_all (h : IsRegularHeptagon G) :
    let u := Real.cos (Real.pi/7)
    let ρ := 2/97 * (-111+492*u-356*u^2)
    packingDensity G = ρ ∧ dlDensity G = ρ ∧
    (∀ S, Family G S → ∀ c, densityOf S c ≤ ρ) ∧
    ∃ e : Aff, ∃ r : ℝ, Similar e r ∧ e '' H = G ∧
      DoubleLattice G (mapCopies e articlePacking) ∧
      (∀ c, densityOf (mapCopies e articlePacking) c = ρ) ∧
      (∀ S, Family G S →
        (∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b) →
        ∀ c, densityOf S c = ρ → ∃ f : ℂ ≃ᵢ ℂ, mapCopies f (mapCopies e articlePacking) = S) := by
  refine ⟨h.densities.1,h.densities.2,fun _ hS => h.upper hS,?_⟩
  obtain ⟨e,r,he,rfl⟩ := h.represent
  exact ⟨e,r,he,rfl,article_double.affine e,
    fun c => (he.density articlePacking c).trans (article_density _),
    fun _ hS hp _ hd => unique_similar he hS hp hd⟩

theorem local_double_all (h : IsRegularHeptagon G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → hausdorffDist K G < ε →
      dlDensity G ≤ dlDensity K ∧ (dlDensity K = dlDensity G ↔ AffineImage G K) := by
  obtain ⟨η,hη,hl⟩ := local_double_lattice
  obtain ⟨e,r,he,rfl⟩ := h.represent
  refine ⟨r*(η/2),mul_pos he.pos (half_pos hη),?_⟩
  intro K hK hnear
  have hn := he.hausdorff hK (H_body.affine e) hη hnear
  rw [show e.symm '' (e '' H) = H from e.toEquiv.symm_image_image H] at hn
  obtain ⟨h1,h2⟩ := hl _ (hK.affine e.symm) hn
  rw [hK.affine_dlDensity,← H_body.affine_dlDensity e] at h1 h2
  refine ⟨h1,?_,?_⟩
  · intro hd
    have hf : AffineImage H (e.symm '' K) := by
      by_contra hf
      exact (h2 hf).ne hd.symm
    obtain ⟨f,hh⟩ := hf
    refine ⟨(e.symm.trans f).trans e,?_⟩
    have hk := congrArg (image e) hh
    rw [show e '' (e.symm '' K) = K from e.toEquiv.image_symm_image K,image_image] at hk
    rw [image_image]
    simpa only [AffineEquiv.trans_apply,AffineEquiv.symm_apply_apply] using hk
  · rintro ⟨f,rfl⟩
    exact (H_body.affine e).affine_dlDensity f

theorem local_corollary_all (h : IsRegularHeptagon G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, Body K → hausdorffDist K G < ε →
      packingDensity G ≤ packingDensity K ∧
      (¬ (∃ e : ℂ ≃ᵃ[ℝ] ℂ, e '' G = K) → packingDensity G < packingDensity K) := by
  obtain ⟨ε,hε,hL⟩ := local_double_all h
  refine ⟨ε,hε,?_⟩
  intro K hK hn
  obtain ⟨hl,he⟩ := hL K hK hn
  rw [h.densities.1,← h.densities.2]
  exact ⟨hl.trans hK.dlDensity_le,fun ha =>
    (hl.lt_of_ne (fun hh => ha (he.mp hh.symm))).trans_le hK.dlDensity_le⟩

end
end Pessimal.Seven
