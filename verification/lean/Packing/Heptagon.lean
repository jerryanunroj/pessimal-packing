module

public import Packing.Angles
public import Packing.Bounds
public import Heptagon.Local

@[expose] public section

/- The periodic conclusion in the same convention as the heptagon
drawn in the article, with congruence acting on the entire family. -/
namespace Pessimal.Seven
noncomputable section
open Set Heptagon

theorem budget : LocalBudget :=
  ⟨fun F g e => sub_nonneg.mpr (F.score g e),fun F g => charge_bound F g⟩

theorem localRigid : LocalRigid := @Heptagon.local_marked

theorem upper {S : Set (Set ℂ)} (hs : Pessimal.Family H S) (c : ℝ → ℂ) :
    Pessimal.densityOf S c ≤ density :=
  (Heptagon.family_optimal c).2 ⟨S,family_H hs,rfl⟩

theorem densities : packingDensity H = density ∧ dlDensity H = density :=
  article_densities_of_upper fun S hs => (Heptagon.family_optimal _).2 ⟨S,hs,rfl⟩

theorem maximum (c : ℝ → ℂ) :
    IsGreatest {d | ∃ S, Pessimal.Family H S ∧ Pessimal.densityOf S c = d} density := by
  refine ⟨⟨articlePacking,article_double.family,article_density c⟩,?_⟩
  rintro _ ⟨_,hs,rfl⟩
  exact upper hs c

theorem delta_eq : delta H = critical :=
  (delta_horizontal_of_upper densities.1.le).trans F_horizontal

theorem unique {S : Set (Set ℂ)} (hs : Pessimal.Family H S)
    (hp : ∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b)
    {c : ℝ → ℂ} (hd : Pessimal.densityOf S c = density) :
    ∃ e : ℂ ≃ᵢ ℂ, (fun T => e '' T) '' articlePacking = S :=
  article_unique_of_local budget localRigid hs hp hd

/-- The displayed density formula, attainment, and double-periodic rigidity. -/
theorem regular_heptagon :
    let u := Real.cos (Real.pi/7)
    let ρ := 2/97 * (-111+492*u-356*u^2)
    packingDensity H = ρ ∧ dlDensity H = ρ ∧ DoubleLattice H articlePacking ∧
    (∀ c, Pessimal.densityOf articlePacking c = ρ) ∧
    (∀ S, Pessimal.Family H S → ∀ c, Pessimal.densityOf S c ≤ ρ) ∧
    (∀ S, Pessimal.Family H S →
      (∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b) →
      Pessimal.densityOf S (fun _ => 0) = ρ →
      ∃ e : ℂ ≃ᵢ ℂ, (fun T => e '' T) '' articlePacking = S) :=
  ⟨densities.1,densities.2,article_double,article_density,fun _ hs => upper hs,
    fun _ hs hp hd => unique hs hp hd⟩

theorem gap_of_universal (hb : ∀ K, Body K → 44/25 * delta K ≤ Pessimal.area K) :
    22/25 ≤ bodyInf dlDensity ∧ bodyInf dlDensity ≤ bodyInf packingDensity ∧
    bodyInf packingDensity ≤ packingDensity H ∧ packingDensity H = density := by
  obtain ⟨h1,h2,h3⟩ := body_bounds H_body hb
  exact ⟨h1,h2,h3,densities.1⟩

end
end Pessimal.Seven

