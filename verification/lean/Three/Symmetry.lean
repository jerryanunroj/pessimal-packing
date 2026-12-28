module

public import KernelH.Continuous
public import Three.Transfer

@[expose] public section

/- The short transfer as a function of the two moving copies. We may
lift each normal angle independently. For the direction of the edge
we use a local angle measured from the edge at the point in question.
This avoids a discontinuity of the principal argument. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set
open scoped ComplexConjugate

variable {A B : Set ℂ} {α β : ℝ}

private theorem same_angle (h : (α : Angle) = (β : Angle)) : Same α β := by
  obtain ⟨k,hk⟩ := Angle.coe_eq_zero_iff.mp
    (show ((α - β : ℝ) : Angle) = 0 by rw [Angle.coe_sub,h,sub_self])
  rw [zsmul_eq_mul] at hk
  exact ⟨7*k,by push_cast; linarith [congrArg (fun r : ℝ => (k:ℝ)*r) t_seven]⟩

/-- Any lifts of the three directions can be used. -/
theorem short_lift {θ : ℝ} (hd : Same (direction A B) θ)
    (ha : Same (normalAngle A) α) (hb : Same (normalAngle B) β) :
    shortTransfer A B = pair (length A B) (θ-α) (θ+π-β) := by
  exact ((picked _ _).lift (hd.sub ha) ((hd.add (Same.refl π)).sub hb)).unique (picked _ _) _

/-- Moving the centers and rotating the copies continuously gives a
continuous transfer, provided their centers stay distinct. No particular
representative of either normal angle is prescribed. -/
theorem short_continuous {X : Type*} [TopologicalSpace X]
    {U V : X → Set ℂ} {a b : X → ℝ} (hu : Continuous fun x => center (U x))
    (hv : Continuous fun x => center (V x)) (ha : Continuous a) (hb : Continuous b)
    (hu' : ∀ x, Same (normalAngle (U x)) (a x))
    (hv' : ∀ x, Same (normalAngle (V x)) (b x))
    (hne : ∀ x, center (U x) ≠ center (V x)) :
    Continuous (fun x => shortTransfer (U x) (V x)) := by
  let d x := edge (U x) (V x)
  have hd : Continuous d := hv.sub hu
  have dn (x) : d x ≠ 0 := sub_ne_zero.mpr (hne x).symm
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => pair p.1 p.2.1 p.2.2) :=
    pair_continuous (by fun_prop) (by fun_prop) (by fun_prop)
  rw [continuous_iff_continuousAt]
  intro x
  let θ y := (d y/d x).arg + (d x).arg
  have ht : ContinuousAt θ x := by
    have hs : d x / d x ∈ Complex.slitPlane := by
      rw [div_self (dn x)]
      exact Or.inl (by simp)
    exact ((Complex.continuousAt_arg hs).comp (f := fun y => d y/d x) (hd.div_const (d x)).continuousAt).add
      continuousAt_const
  have he (y) : Same (direction (U y) (V y)) (θ y) := by
    apply same_angle
    change ((d y).arg : Angle) = (((d y/d x).arg + (d x).arg : ℝ) : Angle)
    rw [Angle.coe_add,Complex.arg_div_coe_angle (dn y) (dn x),sub_add_cancel]
  have hl : Continuous fun y => length (U y) (V y) := hu.dist hv
  exact (hc.continuousAt.comp (hl.continuousAt.prodMk
    ((ht.sub ha.continuousAt).prodMk ((ht.add continuousAt_const).sub hb.continuousAt)))).congr
      (Filter.Eventually.of_forall fun y => (short_lift (he y) (hu' y) (hv' y)).symm)

private theorem image_data {e : ℂ ≃ᵢ ℂ} {r : ℂ} {θ : ℝ} {rev : Bool}
    (h : UnitCopy A) (hf : ∀ z, e z = r + unit θ * reflect rev z) :
    center (e '' A) = e (center A) ∧
    Same (normalAngle (e '' A)) (θ + if rev then -normalAngle A else normalAngle A) := by
  let a := normalAngle A
  obtain ⟨f,hf'⟩ := make_isometry (center A) a false
  have eA : f '' regular = A := (map_regular hf').trans (by
    rw [center,toPt_asC]; exact h.place.symm)
  have hfa (z : ℂ) : (f.trans e) z =
      e (center A) + unit (θ + if rev then -a else a) * reflect rev z := by
    rw [IsometryEquiv.trans_apply,hf',hf,hf (center A),← unit_mul]
    cases rev <;> simp [reflect,unit_conj,mul_add,mul_assoc,add_assoc]
  have hx := map_regular hfa
  have hu : UnitCopy (e '' A) := by
    obtain ⟨g,hg⟩ := h
    exact ⟨g.trans e,by rw [← hg,image_image]; rfl⟩
  rw [show (f.trans e) '' regular = e '' A by rw [← eA,image_image]; rfl] at hx
  obtain ⟨hc,hn⟩ := hu.parameters hx
  exact ⟨by rw [center,hc,asC_toPt],hn⟩

private theorem direction_image {e : ℂ ≃ᵢ ℂ} {r : ℂ} {θ : ℝ} {rev : Bool}
    (ha : center (e '' A) = e (center A)) (hb : center (e '' B) = e (center B))
    (hne : center A ≠ center B) (hf : ∀ z, e z = r + unit θ * reflect rev z) :
    Same (direction (e '' A) (e '' B)) (θ + if rev then -direction A B else direction A B) := by
  have ed : edge (e '' A) (e '' B) = unit θ * reflect rev (edge A B) := by
    rw [edge,hb,ha,hf,hf (center A),add_sub_add_left_eq_sub,← mul_sub]
    cases rev <;> simp [edge,reflect]
  have hn : edge A B ≠ 0 := sub_ne_zero.mpr hne.symm
  have hu : unit θ ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)
  have hθ : ((unit θ).arg : Angle) = (θ : Angle) := by
    have h : unit θ = (↑(Angle.cos θ) + ↑(Angle.sin θ)*Complex.I : ℂ) := by
      simpa only [Angle.cos_coe,Angle.sin_coe,unit] using Complex.mk_eq_add_mul_I (cos θ) (sin θ)
    rw [h,Complex.arg_cos_add_sin_mul_I_coe_angle]
  apply same_angle
  have hp : reflect rev (edge A B) ≠ 0 := by cases rev <;> simp [reflect,hn]
  rw [direction,ed,Complex.arg_mul_coe_angle hu hp,hθ,Angle.coe_add]
  cases rev <;> simp [reflect,direction,Complex.arg_conj_coe_angle]

/-- Direct motions preserve F. An orientation-reversing isometry also
preserves it if we traverse the image edge in the opposite direction. -/
theorem short_isometry {e : ℂ ≃ᵢ ℂ} {r : ℂ} {θ : ℝ} {rev : Bool}
    (ha : UnitCopy A) (hb : UnitCopy B) (hne : center A ≠ center B)
    (hf : ∀ z, e z = r + unit θ * reflect rev z) :
    (if rev then shortTransfer (e '' B) (e '' A) else shortTransfer (e '' A) (e '' B))
      = shortTransfer A B := by
  obtain ⟨ea,ma⟩ := image_data ha hf
  obtain ⟨eb,mb⟩ := image_data hb hf
  have hl : length (e '' A) (e '' B) = length A B := by rw [length,ea,eb,e.dist_eq]; rfl
  cases rev
  · rw [ite_eq_right (by decide),short_lift (direction_image ea eb hne hf) ma mb,hl]
    simp only [Bool.false_eq_true,ite_false,shortTransfer,add_sub_add_left_eq_sub]
    congr 1
    ring
  · have hd := direction_image eb ea hne.symm hf
    have neg : Same (direction B A) (direction A B + π) := by
      have hn : edge A B ≠ 0 := sub_ne_zero.mpr hne.symm
      apply same_angle
      rw [direction,show edge B A = -edge A B from (neg_sub _ _).symm,
        Complex.arg_neg_coe_angle hn,Angle.coe_add]
      rfl
    have k : Same (direction (e '' B) (e '' A)) (θ + -(direction A B + π)) :=
      hd.trans ((Same.refl _).add neg.neg)
    rw [ite_eq_left rfl,short_lift k mb ma,
      show length (e '' B) (e '' A) = length A B from (dist_comm _ _).trans hl]
    simp only [ite_true,shortTransfer]
    rw [show θ + -(direction A B + π) - (θ + -normalAngle B) =
        -(direction A B + π - normalAngle B) by ring,
      show θ + -(direction A B + π) + π - (θ + -normalAngle A) =
        -(direction A B - normalAngle A) by ring,pair_reflect]

end
end Pessimal.Seven.Three
