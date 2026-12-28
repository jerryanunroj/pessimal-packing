module

public import Packing.Periods
public import Packing.Uniqueness

@[expose] public section

/- The article places a vertex at 1. The angular certificate places an
outward normal there. The two heptagons are negatives, and the corresponding
double-lattice families differ by translation by W. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set MeasureTheory Filter Topology
open scoped Real

def H : Set ℂ := closedCopy t origin

def articlePacking : Set (Set ℂ) := range (doubleCopy H horizontal vertical offset)

theorem H_eq : H = turn 0 regular := (negative_copy origin).symm

theorem H_body : Body H := by rw [H_eq]; exact body.turn _

theorem H_area : Pessimal.area H = 7*u*v := by rw [H_eq,area_turn,area]

theorem H_explicit : H = convexHull ℝ
    ((fun j : ℤ => (⟨Real.cos (2*j*(π/7)),Real.sin (2*j*(π/7))⟩ : ℂ)) '' Icc 0 6) := by
  have he (j : ℤ) : vertex t origin j = unit (((1-j:ℤ):ℝ)*(2*t)) := by
    rw [vertex,show origin.asC = 0 from rfl,zero_add]
    push_cast
    ring_nf
  let f := fun j : ℤ => unit ((j:ℝ)*(2*t))
  have hf (j : ℤ) : f j = f (j%7) := by
    have hr : (((j%7:ℤ):ℝ)+7*((j/7:ℤ):ℝ)) = j := by
      exact_mod_cast Int.emod_add_mul_ediv j 7
    have ha : (j:ℝ)*(2*t) = ((j%7:ℤ):ℝ)*(2*t)+((j/7:ℤ):ℝ)*(2*π) := by
      rw [← t_seven]
      linarith [congrArg (fun x : ℝ => x*t) hr]
    apply Complex.ext <;> simp [f,unit,ha,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  have hv : vertices t origin = f '' Icc 0 6 := by
    ext z
    constructor
    · rintro ⟨j,_,rfl⟩
      rw [he]
      exact ⟨_,by simpa [idx] using idx_mod (1-j),(hf _).symm⟩
    · rintro ⟨j,_,rfl⟩
      have hv := vertex_in t origin (1-j)
      rwa [he,sub_sub_cancel] at hv
  rw [H,closedCopy_hull,hv]
  have heq (j : ℤ) : f j = ⟨Real.cos (2*j*(π/7)),Real.sin (2*j*(π/7))⟩ := by
    unfold f t unit
    rw [show (j:ℝ)*(2*(π/7)) = 2*j*(π/7) by ring]
  rw [funext heq]

theorem lattice_explicit (i j : ℤ) :
    periodVec horizontal vertical (i,j) = ⟨i*d,j*(2*Y)⟩ := by
  apply Complex.ext <;> simp [horizontal,vertical,periodVec]

theorem articlePacking_explicit : articlePacking =
    {T | ∃ i j : ℤ,
      T = (fun z : ℂ => (⟨i*d,j*(2*Y)⟩ : ℂ) + z) '' H ∨
      T = (fun z : ℂ => (⟨i*d,j*(2*Y)⟩ : ℂ) + ((⟨X,Y⟩ : ℂ)-z)) '' H} := by
  ext T
  have he (i j : ℤ) : doubleCopy H horizontal vertical offset (true,i,j) =
      (fun z : ℂ => (⟨i*d,j*(2*Y)⟩ : ℂ) + ((⟨X,Y⟩ : ℂ)-z)) '' H := by
    simp only [doubleCopy,translate,turn,ite_true,lattice_explicit,image_image,offset]
  have hf (i j : ℤ) : doubleCopy H horizontal vertical offset (false,i,j) =
      (fun z : ℂ => (⟨i*d,j*(2*Y)⟩ : ℂ) + z) '' H := by
    simp only [doubleCopy,translate,Bool.false_eq_true,ite_false,lattice_explicit]
  constructor
  · rintro ⟨⟨r,i,j⟩,rfl⟩
    cases r
    · exact ⟨i,j,Or.inl (hf i j)⟩
    · exact ⟨i,j,Or.inr (he i j)⟩
  · rintro ⟨i,j,h|h⟩
    · exact ⟨_,(hf i j).trans h.symm⟩
    · exact ⟨_,(he i j).trans h.symm⟩

private def exchange (i : Bool × ℤ × ℤ) : Bool × ℤ × ℤ := (!i.1,i.2)

private theorem exchange_twice (i : Bool × ℤ × ℤ) : exchange (exchange i) = i := by
  simp [exchange]

private theorem exchange_copy (i : Bool × ℤ × ℤ) :
    translate offset (doubleCopy regular horizontal vertical (-offset) (exchange i)) =
      doubleCopy H horizontal vertical offset i := by
  rcases i with ⟨r,n⟩
  cases r <;> simp only [H_eq,exchange,doubleCopy,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false,translate,turn,image_image]
  all_goals congr 1; funext z; abel

theorem translated_model : translate offset '' model = articlePacking := by
  ext T
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    refine ⟨exchange i,?_⟩
    rw [← exchange_copy,exchange_twice]
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨exchange i,rfl⟩,exchange_copy i⟩


theorem article_clear : DoubleClear H horizontal vertical offset := by
  intro i j hne
  have hd := clear (i := exchange i) (j := exchange j)
    (fun he => hne (by simpa only [exchange_twice] using congrArg exchange he))
  rw [← exchange_copy,← exchange_copy,interior_translate,interior_translate]
  apply disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  exact disjoint_left.mp hd hu (add_left_cancel he ▸ hv)

theorem article_double : DoubleLattice H articlePacking :=
  ⟨_,_,_,covolume_pos.ne',article_clear,rfl⟩

theorem article_limit (c : ℝ → ℂ) :
    Tendsto (fun R => fraction (⋃₀ articlePacking) (c R) R) atTop (𝓝 density) := by
  have ht := article_clear.density_limit H_body covolume_pos.ne' c
  rw [abs_of_pos covolume_pos,covolume,H_area] at ht
  have he : 2 * (7*u*v) / (4 * critical) = density := by rw [← density_eq]; ring
  rwa [he] at ht

theorem article_density (c : ℝ → ℂ) : Pessimal.densityOf articlePacking c = density :=
  (article_limit c).limsup_eq

variable {S : Set (Set ℂ)}

theorem family_H (h : Pessimal.Family H S) : Pessimal.Family regular S := by
  apply h.of_isometry (e := IsometryEquiv.neg ℂ)
  rw [H_eq]
  simp only [turn,zero_sub]
  rfl

theorem article_densities_of_upper
    (hu : ∀ S, Heptagon.Family S → Heptagon.densityOf S (fun _ => 0) ≤ density) :
    packingDensity H = density ∧ dlDensity H = density := by
  have hub : packingDensity H ≤ density := by
    apply csSup_le
    · exact ⟨_,articlePacking,article_double.family,rfl⟩
    · rintro _ ⟨S,hs,rfl⟩
      exact hu S (family_H hs)
  have hc := H_body.dlDensity_le
  have hlow := (article_density _).symm.trans_le article_double.le_density
  exact ⟨le_antisymm hub (hlow.trans hc),le_antisymm (hc.trans hub) hlow⟩

theorem article_unique_of_local (budget : LocalBudget) (hl : LocalRigid)
    (hs : Pessimal.Family H S)
    (hp : ∃ a b : ℂ, LinearIndependent ℝ ![a,b] ∧ IsPeriod S a ∧ IsPeriod S b)
    {c : ℝ → ℂ} (hd : Pessimal.densityOf S c = density) :
    ∃ e : ℂ ≃ᵢ ℂ, (fun T => e '' T) '' articlePacking = S := by
  obtain ⟨e,he⟩ := unique_of_local budget hl (family_H hs) (doublyPeriodic_iff.mpr hp) hd
  let f := (IsometryEquiv.addLeft offset).symm.trans e
  have eq (T : Set ℂ) : f '' translate offset T = e '' T := by
    rw [translate,image_image]
    congr 1
    funext z
    exact congrArg e ((IsometryEquiv.addLeft offset).symm_apply_apply z)
  refine ⟨f,?_⟩
  rw [← translated_model,image_image]
  simpa only [eq] using he

end
end Pessimal.Seven

