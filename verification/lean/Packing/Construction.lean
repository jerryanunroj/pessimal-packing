module

public import Packing.Midpoints
public import Packing.Periodic

@[expose] public section

/- Double-lattice construction for every plane convex body. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {z r p q x y : ℂ}

namespace HalfFrame

private theorem periods_eq (n : ℤ × ℤ) :
    periodVec (2*z) (2*(p-q)) n =
      2 * ((n.1:ℝ) • z + (n.2:ℝ) • (p-q)) := by
  simp only [periodVec,Complex.real_smul]
  ring

private theorem clear_shift (h : HalfFrame K z r p q) {m n : ℤ × ℤ}
    (hx : x ∈ interior K) (hy : y ∈ interior K)
    (he : periodVec (2*z) (2*(p-q)) n + x = periodVec (2*z) (2*(p-q)) m + y) :
    n = m := by
  have he' : x-y = periodVec (2*z) (2*(p-q)) (m-n) := by
    rw [periodVec_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm x,he])
  rw [periods_eq] at he'
  obtain ⟨h1,h2⟩ := h.same_copy hx hy he'
  exact (sub_eq_zero.mp (show m-n = 0 from Prod.ext h1 h2)).symm

private theorem clear_cross (h : HalfFrame K z r p q) {m n : ℤ × ℤ}
    (hx : x ∈ interior K) (hy : y ∈ interior K)
    (he : periodVec (2*z) (2*(p-q)) n + x =
      periodVec (2*z) (2*(p-q)) m + (2*q-y)) : False := by
  have hm : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ interior K :=
    h.body.convex.interior hx hy (by norm_num) (by norm_num) (by norm_num)
  have e : x+y = 2*q + periodVec (2*z) (2*(p-q)) (m-n) := by
    rw [periodVec_sub,← add_sub_assoc]
    have e' := congrArg (fun w => w + y - periodVec (2*z) (2*(p-q)) n) he
    convert e' using 1 <;> abel
  rw [periods_eq] at e
  apply h.integer_excluded (m-n).1 (m-n).2
  rw [← smul_add,e] at hm
  convert hm using 1
  simp only [Complex.real_smul]
  push_cast
  ring

theorem clear (h : HalfFrame K z r p q) :
    DoubleClear K (2*z) (2*(p-q)) (2*q) := by
  rintro ⟨i,n⟩ ⟨j,m⟩ hne
  apply disjoint_left.mpr
  intro u h1 h2
  rw [doubleCopy, interior_translate] at h1 h2
  obtain ⟨x,hx,ex⟩ := h1
  obtain ⟨y,hy,ey⟩ := h2
  have e := ex.trans ey.symm
  cases i <;> cases j
  · exact hne (Prod.ext rfl (h.clear_shift hx hy e))
  · change y ∈ interior (turn (2*q) K) at hy
    rw [interior_turn] at hy
    obtain ⟨y,hy,rfl⟩ := hy
    exact h.clear_cross hx hy e
  · change x ∈ interior (turn (2*q) K) at hx
    rw [interior_turn] at hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact h.clear_cross hy hx e.symm
  · change y ∈ interior (turn (2*q) K) at hy
    change x ∈ interior (turn (2*q) K) at hx
    rw [interior_turn] at hx hy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    apply hne
    refine Prod.ext rfl ?_
    apply h.clear_shift hy hx
    have he := congrArg (fun w => w+x+y-2*q) e
    dsimp at he
    convert he using 1 <;> abel

theorem period_area (h : HalfFrame K z r p q) :
    det (2*z) (2*(p-q)) = 4 * F K z := by
  rw [← h.maximal]
  simp [det]
  ring

theorem independent (h : HalfFrame K z r p q) : det (2*z) (2*(p-q)) ≠ 0 :=
  (h.period_area.symm ▸ mul_pos (by norm_num : (0:ℝ) < 4) h.positive : (0:ℝ) < _).ne'

theorem limit (h : HalfFrame K z r p q) (c : ℝ → ℂ) :
    Tendsto (fun R => fraction (⋃₀ range (doubleCopy K (2*z) (2*(p-q)) (2*q))) (c R) R)
      atTop (𝓝 (area K / (2*F K z))) := by
  have ht := h.clear.density_limit h.body h.independent c
  rw [h.period_area, abs_of_pos (mul_pos (by norm_num) h.positive)] at ht
  convert ht using 2
  ring

end HalfFrame

theorem Body.doubleLattice_limit (h : Body K) (hz : z ∈ frontier (sym K)) :
    ∃ S, DoubleLattice K S ∧ ∀ c : ℝ → ℂ,
      Tendsto (fun R => fraction (⋃₀ S) (c R) R) atTop (𝓝 (area K / (2 * F K z))) := by
  obtain ⟨r,p,q,hf⟩ := h.exists_halfFrame hz
  exact ⟨_,⟨_,_,_,hf.independent,hf.clear,rfl⟩,hf.limit⟩

theorem Body.doubleLattice (h : Body K) (hz : z ∈ frontier (sym K)) :
    ∃ S, DoubleLattice K S ∧ ∀ c, densityOf S c = area K / (2 * F K z) := by
  obtain ⟨S,hs,ht⟩ := h.doubleLattice_limit hz
  exact ⟨S,hs,fun c => (ht c).limsup_eq⟩

theorem Body.deltaPacking (h : Body K) :
    ∃ S, DoubleLattice K S ∧ ∀ c, densityOf S c = area K / (2 * delta K) := by
  obtain ⟨z,hz,he⟩ := h.exists_delta
  rw [← he]
  exact h.doubleLattice hz

theorem Body.delta_lower_bound (h : Body K) :
    area K / (2 * delta K) ≤ dlDensity K := by
  obtain ⟨S,hs,he⟩ := h.deltaPacking
  exact (he _).symm.trans_le hs.le_density

theorem Body.dlDensity_le (h : Body K) : dlDensity K ≤ packingDensity K := by
  obtain ⟨S,hs,_⟩ := h.deltaPacking
  exact hs.density_le

theorem Body.universalPacking (h : Body K) (hb : 44/25 * delta K ≤ area K) :
    ∃ S, DoubleLattice K S ∧ ∀ c, 22/25 ≤ densityOf S c := by
  obtain ⟨S,hs,he⟩ := h.deltaPacking
  refine ⟨S,hs,?_⟩
  intro c
  rw [he,le_div_iff₀ (mul_pos (by norm_num) h.delta_pos)]
  linarith

theorem Body.universal_lower_bound (h : Body K) (hb : 44/25 * delta K ≤ area K) :
    22/25 ≤ dlDensity K := by
  obtain ⟨S,hs,he⟩ := h.universalPacking hb
  exact (he _).trans hs.le_density

end
end Pessimal

