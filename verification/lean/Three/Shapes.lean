module

public import Packing.Horizontal

@[expose] public section

/- Unit regular heptagons as sets. Their centers are intrinsic, and
   the angles of their outward normals are intrinsic modulo 2π/7. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Real Set
open scoped ComplexConjugate

def UnitCopy (A : Set ℂ) : Prop := ∃ e : ℂ ≃ᵢ ℂ, e '' H = A

variable {A B : Set ℂ} {α β : ℝ} {p q : Pt}

theorem unitCopy_iff : UnitCopy A ↔ ∃ p : Pt, ∃ θ : ℝ, A = closedCopy θ p := by
  have hn : H = (IsometryEquiv.neg ℂ) '' regular := by
    rw [H_eq,Pessimal.turn]
    simp only [zero_sub]
    rfl
  constructor
  · rintro ⟨e,rfl⟩
    rw [hn,image_image]
    exact all_isometries ((IsometryEquiv.neg ℂ).trans e)
  · rintro ⟨p,θ,rfl⟩
    obtain ⟨e,he⟩ := closedCopy_congruent θ p
    refine ⟨(IsometryEquiv.neg ℂ).symm.trans e,?_⟩
    rw [hn,image_image]
    simpa only [IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply] using he

/-- A vertex of one representation is no farther than t from a
    normal of the other. Membership forces this distance to be t. -/
theorem same_of_copy (h : closedCopy α p = closedCopy β p) : Same α β := by
  let a := α+t
  have hm := vertices_subset α p (vertex_in α p 0)
  rw [h] at hm
  obtain ⟨j,hj⟩ := reduce_angle (a-β) t_pos
  have hb := hm j
  have he : vertex α p 0 = p.asC + unit a := by simp [vertex,a]
  rw [he] at hb
  simp only [axes,Complex.add_re,Complex.add_im,Pt.asC,add_sub_cancel_left,unit] at hb
  have hc : cos (a-β+j*(2*t)) ≤ cos t := by
    rw [show a-β+j*(2*t) = a+(-β+j*(2*t)) by ring,cos_add]
    exact hb
  have ha : |a-β+j*(2*t)| = t := by
    apply hj.eq_or_lt.resolve_right
    intro hl
    have hh := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [t_seven,t_pos]) hl
    rw [cos_abs] at hh
    exact hc.not_gt hh
  rcases le_total 0 (a-β+j*(2*t)) with hr|hr
  · rw [abs_of_nonneg hr] at ha
    exact ⟨-j,by unfold a at ha; push_cast; linarith⟩
  · rw [abs_of_nonpos hr] at ha
    exact ⟨-j-1,by unfold a at ha; push_cast; linarith⟩

theorem copy_iff : closedCopy α p = closedCopy β q ↔ p = q ∧ Same α β := by
  constructor
  · intro h
    obtain rfl := closedCopy_center h
    exact ⟨rfl,same_of_copy h⟩
  · rintro ⟨rfl,h⟩
    exact same_copy h _

/-- The fallback value is immaterial. Every geometric statement about
    a chosen center and mark assumes the set is a UnitCopy. -/
def pose (A : Set ℂ) : Pt × ℝ := by
  classical
  exact if h : ∃ p : Pt × ℝ, A = closedCopy p.2 p.1 then Classical.choose h else (origin,0)

def point (A : Set ℂ) : Pt := (pose A).1
def center (A : Set ℂ) : ℂ := (point A).asC
def normalAngle (A : Set ℂ) : ℝ := (pose A).2

theorem UnitCopy.place (h : UnitCopy A) :
    A = closedCopy (normalAngle A) (point A) := by
  obtain ⟨p,θ,he⟩ := unitCopy_iff.mp h
  have hex : ∃ p : Pt × ℝ, A = closedCopy p.2 p.1 := ⟨(p,θ),he⟩
  unfold point normalAngle pose
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem UnitCopy.parameters (h : UnitCopy A) (he : A = closedCopy α p) :
    point A = p ∧ Same (normalAngle A) α :=
  copy_iff.mp (h.place.symm.trans he)

theorem UnitCopy.center_mem (h : UnitCopy A) : center A ∈ interior A := by
  have hi := open_at_center (normalAngle A) (point A)
  rw [← h.place] at hi
  exact hi

theorem centers_ne (ha : UnitCopy A) (hb : UnitCopy B)
    (hab : Disjoint (interior A) (interior B)) : point A ≠ point B := by
  intro he
  have h : center A = center B := congrArg Pt.asC he
  exact disjoint_left.mp hab ha.center_mem (h.symm ▸ hb.center_mem)

theorem clear_iff {ω : Pt → ℝ} :
    Disjoint (interior (closedCopy (ω p) p)) (interior (closedCopy (ω q) q)) ↔
      Nonoverlap ω p q := by
  rw [← openCopy_interior,← openCopy_interior,disjoint_left]
  exact ⟨fun h x hp hq => h (a := x.asC) hp hq,fun h z hp hq => h (toPt z) hp hq⟩

/-- The linear part of a plane isometry is a rotation, possibly
    preceded by reflection in the horizontal axis. -/
def reflect (rev : Bool) (z : ℂ) := if rev then conj z else z

theorem decompose (e : ℂ ≃ᵢ ℂ) : ∃ θ : ℝ, ∃ rev : Bool,
    ∀ z : ℂ, e z = e 0 + unit θ * reflect rev z := by
  obtain ⟨a,rot⟩ := linear_isometry_complex e.toRealLinearIsometryEquiv
  obtain ⟨θ,hθ⟩ := unit_circle a
  rcases rot with h|h
  · refine ⟨θ,false,fun z => ?_⟩
    have he := e.toRealLinearIsometryEquiv_apply z
    rw [h,rotation_apply,hθ] at he
    rw [show reflect false z = z from rfl,he]
    abel
  · refine ⟨θ,true,fun z => ?_⟩
    have he := e.toRealLinearIsometryEquiv_apply z
    rw [h,LinearIsometryEquiv.trans_apply,Complex.conjLIE_apply,rotation_apply,hθ] at he
    rw [show reflect true z = conj z from rfl,he]
    abel

theorem make_isometry (x : ℂ) (θ : ℝ) (rev : Bool) :
    ∃ e : ℂ ≃ᵢ ℂ, ∀ z, e z = x + unit θ * reflect rev z := by
  let f := (rotation (Circle.exp θ)).toIsometryEquiv.trans (IsometryEquiv.addLeft x)
  have he (z : ℂ) : f z = x + unit θ * z := by
    have ha : ((Circle.exp θ):ℂ) = unit θ := by
      apply Complex.ext <;> simp [unit,Circle.coe_exp]
    rw [← ha]
    rfl
  cases rev
  · exact ⟨f,he⟩
  · exact ⟨Complex.conjLIE.toIsometryEquiv.trans f,fun z => he (conj z)⟩

theorem map_regular {e : ℂ ≃ᵢ ℂ} {x : ℂ} {rev : Bool}
    (hf : ∀ z, e z = x + unit α * reflect rev z) :
    e '' regular = closedCopy α (toPt x) := by
  cases rev
  · exact regular_image e _ _ hf
  · exact regular_reverse_image e _ _ hf

theorem map_H {e : ℂ ≃ᵢ ℂ} {x : ℂ} {rev : Bool}
    (hf : ∀ z, e z = x + unit α * reflect rev z) :
    e '' H = closedCopy (α+t) (toPt x) := by
  have h (z : ℂ) : ((IsometryEquiv.neg ℂ).trans e) z = x + unit (α+π) * reflect rev z := by
    change e (-z) = _
    rw [hf,← unit_mul,show unit π = -1 by apply Complex.ext <;> simp [unit]]
    cases rev <;> simp [reflect]
  rw [H_eq,Pessimal.turn,image_image]
  simp only [zero_sub]
  exact (map_regular h).trans (same_copy ⟨3,by push_cast; linarith [t_seven]⟩ _)

theorem center_image (e : ℂ ≃ᵢ ℂ) : center (e '' H) = e 0 := by
  obtain ⟨θ,rev,h⟩ := decompose e
  have he := (UnitCopy.parameters (A := e '' H) ⟨e,rfl⟩ (map_H h)).1
  rw [center,he,asC_toPt]

end
end Pessimal.Seven.Three
