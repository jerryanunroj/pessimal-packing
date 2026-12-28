module

public import Packing.Placement

@[expose] public section

/- Continuation across an edge. The base has equal phases at its two
endpoints. A sloping edge has opposite phases, and its seventh power in
local coordinates determines which sloping side it was. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon

variable {A : PlanePacking} {x y z τ : ℂ} {i j : Bool}

theorem unit_ne (h : ‖τ‖ = 1) : τ ≠ 0 := norm_pos_iff.mp (h.symm ▸ zero_lt_one)

theorem spin_ne (h : ‖τ‖ = 1) : -(τ^7) ≠ τ^7 := neg_ne_self.mpr (pow_ne_zero _ (unit_ne h))

theorem spin_neg (τ : ℂ) : (-τ)^7 = -(τ^7) := by ring

private theorem base_incompatible {v : ℂ} (hx : Site A x v) (hy : Site A y v) :
    ¬ Leg A x y z := by
  rintro ⟨σ,_,_,hσ,hx',hy',_⟩
  exact spin_ne hσ ((hx'.eq hx).trans (hy.eq hy'))

private theorem slope_incompatible {u v : ℂ} (hx : Site A x u) (hy : Site A y v)
    (hne : u ≠ v) : ¬ Row A x y z := by
  rintro ⟨_,_,_,hx',hy',_⟩
  exact hne ((hx.eq hx').trans (hy'.eq hy))

private theorem base_options (hτ : ‖τ‖ = 1) (hx : Site A x (-(τ^7))) (hy : Site A y (-(τ^7)))
    (e : y = x + τ * d) (h : Options A x y z) :
    ∃ up, z = x + τ * slopeVec false up ∧ Site A z (τ^7) := by
  have hd := Complex.ofReal_ne_zero.mpr d_pos.ne'
  rcases h with ⟨σ,k,_,_,_,hz,he,hf⟩|⟨σ,k,_,hy',_,_,he,_⟩|h|h
  · have eq : τ = σ := mul_right_cancel₀ hd (add_left_cancel (e.symm.trans he))
    subst σ
    exact ⟨k,hf,hz⟩
  · have eq : σ = -τ := by
      apply mul_right_cancel₀ hd
      rw [← sub_eq_iff_eq_add'.mpr he,e]
      ring
    have he' := neg_inj.mp (hy'.eq hy)
    rw [eq,spin_neg] at he'
    exact (spin_ne hτ he').elim
  · exact (base_incompatible hx hy h).elim
  · exact (base_incompatible hy hx h).elim

private theorem slope_options (hτ : ‖τ‖ = 1) (hx : Site A x (-(τ^7))) (hy : Site A y (τ^7))
    (e : y = x + τ * slopeVec i j) (h : Options A x y z) :
    z = x + τ * baseVec i ∨ (z = y - τ * baseVec i ∧ Site A z (τ^7)) := by
  rcases h with h|h|⟨σ,k,l,_,_,hy',_,he,hf⟩|⟨σ,k,l,_,hy',_,hz,he,hf⟩
  · exact (slope_incompatible hx hy (spin_ne hτ) h).elim
  · exact (slope_incompatible hy hx (spin_ne hτ).symm h).elim
  · obtain ⟨rfl,_,rfl⟩ := slope_unique (unit_ne hτ) (hy.eq hy')
      (show τ * slopeVec i j = σ * slopeVec k l by exact add_left_cancel (e.symm.trans he))
    exact .inl hf
  · have hs : τ^7 = (-σ)^7 := by rw [spin_neg]; exact hy.eq hy'
    have he' : τ * slopeVec i j = -σ * slopeVec k l := by
      rw [← sub_eq_iff_eq_add'.mpr e,neg_mul,← sub_eq_iff_eq_add'.mpr he,neg_sub]
    obtain ⟨hik,_,hτσ⟩ := slope_unique (unit_ne hτ) hs he'
    subst k
    refine .inr ⟨?_,?_⟩
    · rw [hf,hτσ]; ring
    · rw [hy.eq hy']
      exact hz

/-- A base pair in its distinguished orientation. -/
structure Base (A : PlanePacking) (x τ : ℂ) : Prop where
  norm : ‖τ‖ = 1
  left : Site A x (-(τ^7))
  right : Site A (x + τ * d) (-(τ^7))

theorem Base.apex (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid) (up : Bool) :
    Site A (x + τ * slopeVec false up) (τ^7) := by
  have hne : x ≠ x + τ * d := by
    exact fun e => (mul_ne_zero (unit_ne h.norm) (Complex.ofReal_ne_zero.mpr d_pos.ne'))
      (add_left_cancel ((add_zero x).trans e) |>.symm)
  have hd : ‖x + τ * d - x‖ < 2 := by
    rw [add_sub_cancel_left,norm_mul,h.norm,one_mul,Complex.norm_real,Real.norm_of_nonneg d_pos.le]
    linarith [d_bounds.2]
  obtain ⟨z,w,hz,hw,hneq⟩ := hs.two hl h.left.mem h.right.mem hne hd
  obtain ⟨i,ei,hi⟩ := base_options h.norm h.left h.right rfl hz
  obtain ⟨j,ej,hj⟩ := base_options h.norm h.left h.right rfl hw
  have hne' : i ≠ j := fun e => hneq (ei.trans (by rw [e,← ej]))
  have hu : up = i ∨ up = j := by cases i <;> cases j <;> cases up <;> simp_all
  rcases hu with rfl|rfl
  · exact ei ▸ hi
  · exact ej ▸ hj


private theorem slope_force (hs : AllStars A) (hl : LocalRigid)
    (hτ : ‖τ‖ = 1) (hx : Site A x (-(τ^7))) (hy : Site A y (τ^7))
    (e : y = x + τ * slopeVec i j) :
    Site A (y - τ * baseVec i) (τ^7) := by
  have hne : x ≠ y := by
    intro he
    rw [← he] at hy
    exact spin_ne hτ (hx.eq hy)
  have hd : ‖y-x‖ < 2 := by
    rw [e,add_sub_cancel_left,norm_mul,hτ,one_mul]
    exact slope_short i j
  obtain ⟨z,w,hz,hw,hn⟩ := hs.two hl hx.mem hy.mem hne hd
  rcases slope_options hτ hx hy e hz with ez|⟨ez,hz'⟩
  · rcases slope_options hτ hx hy e hw with ew|⟨ew,hw'⟩
    · exact (hn (ez.trans ew.symm)).elim
    · exact ew ▸ hw'
  · exact ez ▸ hz'

theorem Base.adjacent (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid) (up : Bool) :
    Base A (x + τ * slopeVec false up) (-τ) ∧
      Base A (x + τ * slopeVec false up + τ * d) (-τ) := by
  let y := x + τ * slopeVec false up
  have hy : Site A y (τ^7) := h.apex hs hl up
  have ha := slope_force hs hl h.norm h.left hy
    (show y = x + τ * slopeVec false up from rfl)
  have hb := slope_force hs hl h.norm h.right hy
    (show y = x + τ * d + τ * slopeVec true up by unfold y; rw [leg_eq]; ring)
  have hn : ‖-τ‖ = 1 := by rw [norm_neg,h.norm]
  change Base A y (-τ) ∧ Base A (y + τ * d) (-τ)
  constructor
  · refine ⟨hn,?_,?_⟩
    · rw [spin_neg,neg_neg]
      exact hy
    · rw [spin_neg,neg_neg,neg_mul,← sub_eq_add_neg]
      exact ha
  · refine ⟨hn,?_,?_⟩
    · rw [spin_neg,neg_neg]
      change Site A (y - τ * (-(d:ℂ))) _ at hb
      rwa [mul_neg,sub_neg_eq_add] at hb
    · rw [spin_neg,neg_neg,neg_mul,add_neg_cancel_right]
      exact hy

theorem Base.shift_horizontal (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid) :
    Base A (x + τ * horizontal) τ ∧ Base A (x - τ * horizontal) τ := by
  obtain ⟨h1,h2⟩ := h.adjacent hs hl true
  have h3 := (h2.adjacent hs hl true).1
  have h4 := (h1.adjacent hs hl true).2
  rw [neg_neg] at h3 h4
  have he : horizontal = (d:ℂ) := rfl
  rw [he]
  constructor
  · convert h3 using 1; ring
  · convert h4 using 1; ring

theorem Base.shift_vertical (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid) :
    Base A (x + τ * vertical) τ ∧ Base A (x - τ * vertical) τ := by
  have h1 := ((h.adjacent hs hl true).1.adjacent hs hl false).1
  have h2 := ((h.adjacent hs hl false).1.adjacent hs hl true).1
  rw [neg_neg] at h1 h2
  have he : vertical = slopeVec false true - slopeVec false false := by
    apply Complex.ext <;> simp [vertical,slopeVec]; ring
  rw [he]
  constructor
  · convert h1 using 1; ring
  · convert h2 using 1; ring

end
end Pessimal.Seven

