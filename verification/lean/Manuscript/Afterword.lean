module

public import Packing.Results
public import Manuscript.Statements
public import Comparison.Trapezoids

@[expose] public section

/- Some precise statements about the gap in the final section.
   The question below is an equivalence. Neither side is asserted. -/
namespace Pessimal.Manuscript
noncomputable section
open Set MeasureTheory

theorem ratio_difference :
    1421/100000 < 1 - (22/25)/ρ ∧ 1 - (22/25)/ρ < 1422/100000 := by
  have hp : 0 < ρ := Near.density_positive
  have hd : 892690686126508/1000000000000000 < ρ ∧
      ρ < 892690686126509/1000000000000000 := Seven.density_digits
  rw [lt_sub_comm,div_lt_iff₀ hp,sub_lt_comm,lt_div_iff₀ hp]
  constructor <;> linarith only [hd.1,hd.2]

/-- In normalized coordinates the spare area is half the cap budget.
For eight points the maximum on the indicated interval occurs at 2. -/
theorem spare_area (p : Cert.Params) :
    p.spare false / 2 = (4*(22/25:ℝ)^2 - 3 - (p.d - 2*(22/25))^2)/2 ∧
    p.spare false / 2 ≤ 488/10000 ∧
    (2 ≤ p.d → p.spare true / 2 ≤ 2/100) := by
  simp only [Cert.Params.spare,Cert.Params.poly,Bool.cond_true,Bool.cond_false]
  refine ⟨by ring,?_,?_⟩
  · linarith only [sq_nonneg (p.d - 44/25)]
  · intro h
    linarith only [h,sq_nonneg (p.d-2)]

theorem half_length_iff {K : Set ℂ} (h : Body K) {t : ℝ} (ht : 0 < t) :
    (∃ z ∈ frontier (sym K), F K z ≤ area K / (2*t)) ↔ t ≤ dlDensity K := by
  have e : (∃ z ∈ frontier (sym K), F K z ≤ area K / (2*t)) ↔
      delta K ≤ area K / (2*t) := by
    constructor
    · rintro ⟨_,hz,hz'⟩
      exact (h.delta_le_F hz).trans hz'
    · intro hu
      obtain ⟨z,hz,hz'⟩ := h.exists_delta
      exact ⟨z,hz,hz'.trans_le hu⟩
  rw [e,h.dlDensity_eq,le_div_iff₀ (mul_pos two_pos ht),
      le_div_iff₀ (mul_pos two_pos h.delta_pos)]
  constructor <;> intro h' <;> linarith only [h']

theorem area_guarantee (verified : Cert.Verified) (K : Set ℂ) (h : Body K) :
    ∃ z ∈ frontier (sym K), F K z ≤ 25 * area K / 44 := by
  obtain ⟨z,hz,hz'⟩ := h.exists_delta
  exact ⟨z,hz,by linarith only [hz',Cert.area_bound verified K h]⟩

/-- The geometric question in Section 11 is equivalent to the double
lattice conjecture and would imply the conjecture for all packings. -/
theorem question_iff :
    (∀ K, Body K → ∃ z ∈ frontier (sym K), F K z ≤ area K / (2*ρ)) ↔
      bodyInf dlDensity = ρ ∧ bodyInf packingDensity = ρ := by
  have hp : 0 < ρ := Near.density_positive
  constructor
  · intro h
    have h₇ : dlDensity Seven.H = ρ := Seven.densities.2
    have p₇ : packingDensity Seven.H = ρ := Seven.densities.1
    have ha : ∀ K, Body K → dlDensity Seven.H ≤ dlDensity K := by
      intro K hK
      rw [h₇]
      exact (half_length_iff hK hp).mp (h _ hK)
    obtain ⟨hd,ha'⟩ := body_equal_of_sharp Seven.H_body (h₇.trans p₇.symm) ha
    exact ⟨hd.trans h₇,ha'.trans p₇⟩
  · rintro ⟨h,_⟩ K hK
    apply (half_length_iff hK hp).mpr
    rw [← h]
    apply csInf_le _ (show dlDensity K ∈ dlDensity '' {K | Body K} from ⟨K,hK,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨L,hL,rfl⟩
    change Body L at hL
    rw [hL.dlDensity_eq]
    exact div_nonneg measureReal_nonneg (mul_pos two_pos hL.delta_pos).le

end
end Pessimal.Manuscript
