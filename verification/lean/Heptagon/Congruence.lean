module

public import Heptagon.Density
public import Mathlib.Analysis.Normed.Affine.MazurUlam

@[expose] public section

/- State the result using an arbitrary set of congruent polygons.
   The only geometric requirements are congruence by plane isometries
   and pairwise disjoint topological interiors. -/
namespace Heptagon
noncomputable section
open MeasureTheory Real Metric Filter Topology
open scoped ComplexConjugate

def origin : Pt := ⟨0,0⟩
def regular : Set ℂ := convexHull ℝ (vertices 0 origin)

theorem unit_mul (a b : ℝ) : unit a * unit b = unit (a+b) := by
  apply Complex.ext <;> simp [unit,Real.cos_add,Real.sin_add]
  ring

theorem unit_conj (a : ℝ) : conj (unit a) = unit (-a) := by
  apply Complex.ext <;> simp [unit]

theorem unit_circle (a : Circle) : ∃ w : ℝ, (a:ℂ) = unit w := by
  have sq : (1:ℝ)^2 = (a:ℂ).re^2+(a:ℂ).im^2 := by
    rw [← Circle.norm_coe a,Complex.sq_norm,Complex.normSq_apply]
    ring
  obtain ⟨w,x,y⟩ := exists_direction (by norm_num : (0:ℝ)<1) sq
  rw [one_mul] at x y
  exact ⟨w,Complex.ext x y⟩

theorem regular_vertex (j : ℤ) : vertex 0 origin j = unit (t-j*(2*t)) := by
  have e : origin.asC = 0 := rfl
  rw [vertex,e,zero_add,zero_add]

theorem regular_explicit : regular =
    convexHull ℝ ((fun j : ℤ => (⟨cos ((1-2*j)*(π/7)),sin ((1-2*j)*(π/7))⟩ : ℂ))
      '' Set.Icc 0 6) := by
  have eq (j : ℤ) : vertex 0 origin j =
      (⟨cos ((1-2*j)*(π/7)),sin ((1-2*j)*(π/7))⟩ : ℂ) := by
    rw [regular_vertex,show t-j*(2*t)=(1-2*j)*(π/7) by unfold t; ring]
    rfl
  rw [regular,vertices,idx,Finset.coe_Icc,funext eq]

theorem regular_image (e : ℂ ≃ᵢ ℂ) (p : Pt) (w : ℝ)
    (map : ∀ z, e z = p.asC+unit w*z) : e '' regular = closedCopy w p := by
  have edge (j : ℤ) : e (vertex 0 origin j) = vertex w p j := by
    rw [map,regular_vertex,unit_mul,vertex,show w+(t-j*(2*t))=w+t-j*(2*t) by ring]
  have sets : e '' vertices 0 origin = vertices w p := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨j,_,rfl⟩,rfl⟩
      rw [edge]
      exact vertex_in _ _ _
    · rintro _ ⟨j,_,rfl⟩
      exact ⟨_,vertex_in _ _ j,edge j⟩
  rw [closedCopy_hull,← sets]
  exact e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _

theorem regular_reverse_image (e : ℂ ≃ᵢ ℂ) (p : Pt) (w : ℝ)
    (map : ∀ z, e z = p.asC+unit w*conj z) : e '' regular = closedCopy w p := by
  have edge (j : ℤ) : e (vertex 0 origin j) = vertex w p (1-j) := by
    rw [map,regular_vertex,unit_conj,unit_mul,vertex,
      show w+ -(t-j*(2*t))=w+t-((1-j:ℤ):ℝ)*(2*t) by push_cast; ring]
  have sets : e '' vertices 0 origin = vertices w p := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨j,_,rfl⟩,rfl⟩
      rw [edge]
      exact vertex_in _ _ _
    · rintro _ ⟨j,_,rfl⟩
      exact ⟨_,vertex_in _ _ (1-j),by rw [edge,sub_sub_cancel]⟩
  rw [closedCopy_hull,← sets]
  exact e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _

theorem all_isometries (e : ℂ ≃ᵢ ℂ) : ∃ p w, e '' regular = closedCopy w p := by
  obtain ⟨a,rot⟩ := linear_isometry_complex e.toRealLinearIsometryEquiv
  obtain ⟨w,hw⟩ := unit_circle a
  refine ⟨toPt (e 0),w,?_⟩
  rcases rot with rot|rot
  · apply regular_image
    intro z
    have eq := e.toRealLinearIsometryEquiv_apply z
    rw [rot,rotation_apply,hw] at eq
    rw [asC_toPt,eq]
    abel
  · apply regular_reverse_image
    intro z
    have eq := e.toRealLinearIsometryEquiv_apply z
    rw [rot, LinearIsometryEquiv.trans_apply,Complex.conjLIE_apply,rotation_apply,hw] at eq
    rw [asC_toPt,eq]
    abel

theorem closedCopy_congruent (w : ℝ) (p : Pt) :
    ∃ e : ℂ ≃ᵢ ℂ, e '' regular = closedCopy w p := by
  let a := Circle.exp w
  let e := (rotation a).toIsometryEquiv.trans (IsometryEquiv.addLeft p.asC)
  have ha : (a:ℂ) = unit w := by
    apply Complex.ext <;> simp [a,unit,Circle.coe_exp]
  exact ⟨e,regular_image e p w (fun z => by rw [← ha]; rfl)⟩

/-- All collections of congruent heptagons with disjoint interiors. -/
def Family (S : Set (Set ℂ)) : Prop :=
  (∀ H ∈ S, ∃ e : ℂ ≃ᵢ ℂ, e '' regular = H) ∧ S.PairwiseDisjoint interior

theorem open_at_center (w : ℝ) (p : Pt) : p.asC ∈ interior (closedCopy w p) := by
  rw [← openCopy_interior,openCopy_def]
  intro j
  rw [axes_origin]
  exact u_pos

theorem represent_family {S : Set (Set ℂ)} (h : Family S) :
    ∃ A : PlanePacking, A.covered = ⋃₀ S := by
  classical
  have each (H : ↥S) : ∃ p w, H.val = closedCopy w p := by
    obtain ⟨e,he⟩ := h.1 H H.property
    rw [← he]
    exact all_isometries e
  choose p w hw using each
  have pinj : Function.Injective p := by
    intro H G eq
    apply Subtype.ext
    exact (Set.pairwiseDisjoint_iff.mp h.2 H.property G.property)
      ⟨(p H).asC,by rw [hw]; exact open_at_center _ _,by rw [hw,eq]; exact open_at_center _ _⟩
  let mark := fun q => if e : q ∈ Set.range p then w (Classical.choose e) else 0
  have iden (H : ↥S) : closedCopy (mark (p H)) (p H) = H.val := by
    have ep : p H ∈ Set.range p := ⟨H,rfl⟩
    have eq : Classical.choose ep = H := pinj (Classical.choose_spec ep)
    unfold mark
    rw [dite_eq_left ep,eq]
    exact (hw H).symm
  have clear : ∀ a ∈ Set.range p, ∀ b ∈ Set.range p, a ≠ b → Nonoverlap mark a b := by
    rintro _ ⟨H,rfl⟩ _ ⟨G,rfl⟩ hn z hp hq
    have a : z.asC ∈ openCopy (mark (p H)) (p H) := hp
    have b : z.asC ∈ openCopy (mark (p G)) (p G) := hq
    rw [openCopy_interior,iden] at a b
    have same := Set.pairwiseDisjoint_iff.mp h.2 H.property G.property ⟨z.asC,a,b⟩
    exact hn (congrArg p (Subtype.ext same))
  refine ⟨⟨Set.range p,mark,clear⟩,?_⟩
  ext z
  change (z ∈ ⋃ q ∈ Set.range p, closedCopy (mark q) q) ↔ _
  rw [Set.mem_iUnion₂,Set.mem_sUnion]
  constructor
  · rintro ⟨_,⟨H,rfl⟩,hz⟩
    rw [iden] at hz
    exact ⟨H,H.property,hz⟩
  · rintro ⟨H,hH,hz⟩
    exact ⟨_,⟨⟨H,hH⟩,rfl⟩,by rw [iden]; exact hz⟩

theorem as_family (A : PlanePacking) : ∃ S, Family S ∧ ⋃₀ S = A.covered := by
  let f := fun p => closedCopy (A.mark p) p
  refine ⟨f '' A.centers,⟨?_,?_⟩,Set.sUnion_image f A.centers⟩
  · rintro _ ⟨p,_,rfl⟩
    exact closedCopy_congruent _ _
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn
    have pq : p ≠ q := fun eq => hn (congrArg f eq)
    unfold f Function.onFun
    rw [← openCopy_interior,← openCopy_interior]
    exact Set.disjoint_left.mpr (fun z e g => A.clear p hp q hq pq (toPt z) e g)

def densityOf (S : Set (Set ℂ)) (c : ℝ → ℂ) :=
  limsup (fun R => volume.real ((⋃₀ S) ∩ closedBall (c R) R) /
    volume.real (closedBall (c R) R)) atTop

/-- The maximum disk upper density, even with arbitrary moving centers. -/
theorem family_optimal (c : ℝ → ℂ) :
    IsGreatest { d | ∃ S, Family S ∧ densityOf S c = d }
      (2/97 * (-111+492*Real.cos (Real.pi/7)-356*Real.cos (Real.pi/7)^2)) := by
  constructor
  · obtain ⟨S,h,e⟩ := as_family attaining
    refine ⟨S,h,?_⟩
    unfold densityOf
    rw [e]
    exact (density_attained c).limsup_eq
  · rintro _ ⟨S,h,rfl⟩
    obtain ⟨A,e⟩ := represent_family h
    unfold densityOf
    rw [← e]
    exact A.density_upper c


end
end Heptagon
