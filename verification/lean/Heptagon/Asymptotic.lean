module

public import Heptagon.Window

@[expose] public section

/- Packings can have arbitrary center sets and arbitrary marks. Local
   finiteness is a conclusion. The observation square may move with R. -/
namespace Heptagon
noncomputable section
open Filter Topology Finset

structure PlanePacking where
  centers : Set Pt
  mark : Pt → ℝ
  clear : ∀ p ∈ centers, ∀ q ∈ centers, p ≠ q → Nonoverlap mark p q

def attaining : PlanePacking :=
  ⟨doubleLattice,latticeMark,fun _ hp _ hq => lattice_clear hp hq⟩

namespace PlanePacking
variable (A : PlanePacking)

theorem packed {S : Finset Pt} (inc : (S : Set Pt) ⊆ A.centers) : Packed A.mark S :=
  fun _ hp _ hq => A.clear _ (inc hp) _ (inc hq)

theorem finite (C : Pt) (R : ℝ) :
    {p ∈ A.centers | InSquare R (shift C p)}.Finite := by
  by_contra inf
  let n := ⌈R⌉₊
  obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf ((bins n).card+1)
  have pack := A.packed (S:=S) (fun _ hp => (sub hp).1)
  have box (z : Pt) (hz : z ∈ S.image (shift C)) : InSquare n z := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have e := (sub hp).2
    exact ⟨e.1.trans (Nat.le_ceil R),e.2.trans (Nat.le_ceil R)⟩
  have small := (pack.shifted C).crude box
  rw [card_image_of_injective S (shift_injective C),card] at small
  omega

def centersIn (C : Pt) (R : ℝ) : Finset Pt := (A.finite C R).toFinset

theorem mem_centersIn {C p : Pt} {R : ℝ} :
    p ∈ A.centersIn C R ↔ p ∈ A.centers ∧ InSquare R (shift C p) :=
  (A.finite C R).mem_toFinset

theorem window_bound (C : Pt) {R : ℝ} (hr : 0 ≤ R) :
    ((A.centersIn C R).card:ℝ)*(7*u*v) ≤ 4*(R+4)^2*density :=
  square_upper (C:=C) hr (A.packed (fun _ hp => (A.mem_centersIn.mp hp).1))
    (fun _ hp => (A.mem_centersIn.mp hp).2)

def centerFraction (C : Pt) (R : ℝ) :=
  ((A.centersIn C R).card:ℝ)*(7*u*v)/(4*R^2)

theorem fraction_nonneg (C : Pt) (R : ℝ) : 0 ≤ A.centerFraction C R :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) polygon_area_pos.le) (by positivity)

theorem fraction_upper (C : Pt) {R : ℝ} (hr : 0 < R) :
    A.centerFraction C R ≤ (1+4/R)^2*density := by
  rw [centerFraction,div_le_iff₀ (by positivity : 0 < 4*R^2)]
  apply (A.window_bound C hr.le).trans_eq
  field_simp

def upperCenters (C : ℝ → Pt) : ℝ := limsup (fun R => A.centerFraction (C R) R) atTop

end PlanePacking

theorem attaining_window (C : Pt) (R : ℝ) : attaining.centersIn C R = latticeWindow C R := by
  ext p
  rw [PlanePacking.mem_centersIn,latticeWindow_iff]
  rfl

theorem fraction_lower (C : Pt) {R : ℝ} (hr : 2 ≤ R) :
    (1+(-2)/R)^2*density ≤ attaining.centerFraction C R := by
  have h : 0 < R := by linarith
  rw [PlanePacking.centerFraction,attaining_window,le_div_iff₀ (by positivity : 0 < 4*R^2)]
  apply le_trans _ (square_lower C hr)
  apply le_of_eq
  field_simp
  ring

theorem negligible (a : ℝ) :
    Tendsto (fun R : ℝ => (1+a/R)^2*density) atTop (𝓝 density) := by
  have h : Tendsto (fun R : ℝ => a/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add h).pow 2).mul (tendsto_const_nhds (x:=density))

theorem PlanePacking.centers_upper (A : PlanePacking) (C : ℝ → Pt) :
    A.upperCenters C ≤ density := by
  unfold upperCenters
  apply le_trans _ (negligible 4).limsup_eq.le
  exact limsup_le_limsup ((eventually_gt_atTop (0:ℝ)).mono fun R h => A.fraction_upper (C R) h)
    (isCoboundedUnder_le_of_le _ (fun R => A.fraction_nonneg (C R) R))
    (negligible 4).isBoundedUnder_le

theorem centers_attained (C : ℝ → Pt) :
    Tendsto (fun R => attaining.centerFraction (C R) R) atTop (𝓝 density) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (negligible (-2)) (negligible 4)
  · exact (eventually_ge_atTop (2:ℝ)).mono fun R h => fraction_lower (C R) h
  · exact (eventually_gt_atTop (0:ℝ)).mono fun R h => attaining.fraction_upper (C R) h

theorem square_optimal (C : ℝ → Pt) :
    IsGreatest (Set.range (fun A : PlanePacking => A.upperCenters C)) density :=
  ⟨⟨attaining,(centers_attained C).limsup_eq⟩,by
    rintro _ ⟨A,rfl⟩
    exact A.centers_upper C⟩

theorem square_density (C : ℝ → Pt) :
    sSup (Set.range (fun A : PlanePacking => A.upperCenters C)) =
      2/97 * (-111+492*Real.cos (Real.pi/7)-356*Real.cos (Real.pi/7)^2) :=
  (square_optimal C).csSup_eq

end
end Heptagon
