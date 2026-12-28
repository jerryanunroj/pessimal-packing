module

public import Manuscript.Statements
public import Manuscript.Estimates
public import Manuscript.ShortAngles
public import Manuscript.Afterword
public import Packing.Results
public import Packing.Indexed
public import PeriodicMesh

@[expose] public section

/- Compare the implementation with the statements in the introduction.
   The two descriptions of a double lattice agree even if the two
   unindexed families coincide. See Packing.Indexed for that step. -/
namespace Pessimal.Manuscript
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K G : Set ℂ} {S : Set (Set ℂ)}

theorem body_iff : body K ↔ Body K :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.compact,h.convex,h.interior_nonempty⟩⟩

theorem copies_eq (K : Set ℂ) (a b w : ℂ) :
    range (doubleCopy K a b w) = copies K a b w := by
  ext T
  constructor
  · rintro ⟨⟨u,i,j⟩,rfl⟩
    cases u
    · exact ⟨i,j,Or.inl rfl⟩
    · exact ⟨i,j,Or.inr (image_image _ _ _)⟩
  · rintro ⟨i,j,ht⟩
    rcases ht with h | h
    · exact ⟨(false,i,j),h.symm⟩
    · rw [h]
      exact ⟨(true,i,j),image_image _ _ _⟩

theorem double_iff (hk : Body K) : double K S ↔ DoubleLattice K S := by
  simp only [doubleLattice_iff hk,copies_eq,double,independent_iff]
  rfl

theorem unit_eq : unitHeptagon = Seven.H := Seven.H_explicit.symm

theorem displayed_eq : displayedPacking = Seven.articlePacking := by
  unfold displayedPacking
  rw [unit_eq,← copies_eq]
  rfl

theorem upperDensity_eq (S : Set (Set ℂ)) (c : ℝ → ℂ) :
    upperDensity S c = densityOf S c := (densityOf_eq S c).symm

theorem δ_eq (K : Set ℂ) : δ K = packingDensity K := (packingDensity_eq K).symm

theorem δDL_eq (hk : Body K) : δDL K = dlDensity K := by
  simp only [δDL,dlDensity,double_iff hk,upperDensity_eq]

theorem heptagon_iff : heptagon G ↔ Seven.IsRegularHeptagon G := by
  rw [Seven.IsRegularHeptagon,Seven.H_explicit]
  rfl

theorem value :
    892690686126508/1000000000000000 < ρ ∧ ρ < 892690686126509/1000000000000000 :=
  Seven.density_digits

/-- For a double lattice the upper density is a true limit. -/
theorem share_limit (hk : Body K) (h : DoubleLattice K S) (c : ℝ → ℂ) :
    Tendsto (fun R => share S (c R) R) atTop (𝓝 (densityOf S c)) := by
  obtain ⟨a,b,w,hn,hc,rfl⟩ := h
  rw [hc.density hk hn]
  refine (hc.density_limit hk hn c).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [fraction,area_disk _ hR,inter_comm]
  rfl

/-- Both global arguments can use the same change of scale, origin and orientation. -/
theorem normalize
    (bound : ∀ S, Family Seven.H S → ∀ c, densityOf S c ≤ ρ)
    (rigid : ∀ S, Family Seven.H S → DoublyPeriodic S → ∀ c, densityOf S c = ρ →
        ∃ f : ℂ ≃ᵢ ℂ, mapCopies f Seven.articlePacking = S) :
    regularHeptagon := by
  intro G hG
  obtain ⟨e,r,he,rfl⟩ := (heptagon_iff.mp hG).represent
  have hk := Seven.H_body.affine e
  have hs := Seven.article_double.affine e
  have attained (c : ℝ → ℂ) : densityOf (mapCopies e Seven.articlePacking) c = ρ :=
    (he.density _ c).trans (Seven.article_density _)
  have back {T} (h : Family (e '' Seven.H) T) : Family Seven.H (mapCopies e.symm T) := by
    have h' := he.symm.family h
    rwa [show e.symm '' (e '' Seven.H) = Seven.H from e.toEquiv.symm_image_image _] at h'
  have upper (T) (h : Family (e '' Seven.H) T) (c) : densityOf T c ≤ ρ := by
    rw [← mapCopies_undo e T,he.density]
    exact bound _ (back h) _
  have top : packingDensity (e '' Seven.H) ≤ ρ := by
    refine csSup_le ⟨_,_,hs.family,rfl⟩ ?_
    rintro _ ⟨T,h,rfl⟩
    exact upper T h _
  have bot := (attained _).symm.trans_le hs.le_density
  rw [δ_eq,δDL_eq hk,unit_eq,displayed_eq]
  refine ⟨top.antisymm (bot.trans hs.density_le),(hs.density_le.trans top).antisymm bot,
    fun T h c => ?_,e,r,he.pos,he.distance,rfl,(double_iff hk).mpr hs,fun c => ?_,?_⟩
  · rw [upperDensity_eq]
    exact upper T h c
  · exact (attained c) ▸ share_limit hk hs c
  · intro T hT hp c hd
    rw [upperDensity_eq,← mapCopies_undo e T,he.density] at hd
    have hp' := (doublyPeriodic_iff.mpr hp).affine e.symm
    obtain ⟨f,hf⟩ := rigid _ (back hT) hp' _ hd
    refine ⟨he.motion f,?_⟩
    change mapCopies (he.motion f) (mapCopies e Seven.articlePacking) = T
    rw [he.motion_copies,hf,mapCopies_undo]

/-- The Delaunay averaging argument of the paper. -/
theorem theorem_one : regularHeptagon :=
  normalize Averaging.H7.paired_transfer.2
    (fun _ h hp _ hd => Averaging.H7.paired_unique h hp hd)

/-- A second proof using the finite-window estimate. -/
theorem theorem_one_by_windows : regularHeptagon :=
  normalize (fun _ h => Seven.upper h)
    (fun _ h hp _ hd => Seven.unique h (doublyPeriodic_iff.mp hp) hd)

theorem corollary : localCorollary := by
  intro G hg
  obtain ⟨ε,he,h⟩ := Seven.local_corollary_all (heptagon_iff.mp hg)
  refine ⟨ε,he,fun K hk hn => ?_⟩
  rw [δ_eq,δ_eq]
  exact h _ (body_iff.mp hk) hn

/-- Passing from the finite lemma as printed to Theorem 2. -/
theorem theorem_two_of_finite_lemma (h : Cert.ClosedCoverage) : universalBound := by
  intro K hk
  have hK := body_iff.mp hk
  obtain ⟨S,hs,hd⟩ := hK.deltaPacking
  rw [δDL_eq hK]
  refine ⟨S,(double_iff hK).mpr hs,hK.universal_lower_bound (h.area_bound K hK),fun c => ?_⟩
  rw [hK.dlDensity_eq,← hd c]
  exact share_limit hK hs c

theorem theorem_two_of_coverage (checked : Cert.Verified) : universalBound :=
  theorem_two_of_finite_lemma checked.coverage

theorem interval_of_coverage (checked : Cert.Verified) : densityInterval := by
  have hh : {K | body K} = {K | Body K} := by ext; exact body_iff
  have h₁ : δDL '' {K | Body K} = dlDensity '' {K | Body K} :=
    Set.image_congr (fun _ hk => δDL_eq hk)
  have h₂ : δ '' {K | Body K} = packingDensity '' {K | Body K} :=
    Set.image_congr (fun K _ => δ_eq K)
  simp only [densityInterval,hh,h₁,h₂]
  obtain ⟨_,ha,hb,hg⟩ := Paper.gap checked Seven.isRegular_H
  exact ⟨Paper.strict_infimum checked,ha,hb.trans_eq hg⟩

end
end Pessimal.Manuscript
