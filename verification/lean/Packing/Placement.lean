module

public import Packing.Spin

@[expose] public section

/- Express the equality configuration in complex coordinates.
Both possible orders of the base and both choices of its endpoint
as a sloping side are retained. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Heptagon.ShortEdge

variable {A : PlanePacking} {x y z u v τ : ℂ} {p q r : Pt}

structure Site (A : PlanePacking) (x u : ℂ) : Prop where
  mem : toPt x ∈ A.centers
  phase : spin (A.mark (toPt x)) = u

theorem Site.eq (h : Site A x u) (g : Site A x v) : u = v := h.phase.symm.trans g.phase

def Row (A : PlanePacking) (x y z : ℂ) : Prop :=
  ∃ (τ : ℂ) (up : Bool), ‖τ‖ = 1 ∧
    Site A x (-(τ^7)) ∧ Site A y (-(τ^7)) ∧ Site A z (τ^7) ∧
    y = x + τ * d ∧ z = x + τ * slopeVec false up

def Leg (A : PlanePacking) (x y z : ℂ) : Prop :=
  ∃ (τ : ℂ) (right up : Bool), ‖τ‖ = 1 ∧
    Site A x (-(τ^7)) ∧ Site A y (τ^7) ∧ Site A z (-(τ^7)) ∧
    y = x + τ * slopeVec right up ∧ z = x + τ * baseVec right

def Options (A : PlanePacking) (x y z : ℂ) : Prop :=
  Row A x y z ∨ Row A y x z ∨ Leg A x y z ∨ Leg A y x z

theorem row_of_marked (hp : p ∈ A.centers) (hq : q ∈ A.centers) (hr : r ∈ A.centers)
    (h : Marked A.mark p q r) : Row A p.asC q.asC r.asC := by
  obtain ⟨θ,ep,eq,er,hx,hy,hz⟩ := h
  have hu : Site A p.asC (-(unit θ ^ 7)) :=
    ⟨hp,(spin_iff.mpr ep).trans (spin_add_t θ)⟩
  have hv : Site A q.asC (-(unit θ ^ 7)) :=
    ⟨hq,(spin_iff.mpr eq).trans (spin_add_t θ)⟩
  have hw : Site A r.asC (unit θ ^ 7) := ⟨hr,spin_iff.mpr er⟩
  have he : q.asC = p.asC + unit θ * d := by
    apply Complex.ext <;> simp [unit,Pt.asC] <;> linarith
  rcases hz with ⟨hx',hy'⟩|⟨hx',hy'⟩
  · refine ⟨_,true,unit_norm θ,hu,hv,hw,he,?_⟩
    apply Complex.ext <;> simp [unit,Pt.asC,slopeVec,run] <;> linarith
  · refine ⟨_,false,unit_norm θ,hu,hv,hw,he,?_⟩
    apply Complex.ext <;> simp [unit,Pt.asC,slopeVec,run] <;> linarith

theorem Row.left (h : Row A x y z) : Leg A x z y := by
  obtain ⟨τ,up,hτ,hx,hy,hz,e,f⟩ := h
  exact ⟨τ,false,up,hτ,hx,hz,hy,f,e⟩

theorem Row.right (h : Row A x y z) : Leg A y z x := by
  obtain ⟨τ,up,hτ,hx,hy,hz,e,f⟩ := h
  refine ⟨τ,true,up,hτ,hy,hz,hx,?_,?_⟩
  · rw [e,f,leg_eq]
    ring
  · rw [e]
    change x = x + τ * d + τ * (-(d:ℂ))
    ring

theorem Options.swap (h : Options A x y z) : Options A y x z := by
  unfold Options at *
  tauto

theorem Tight.placement (h : Tight A p q r) (hl : LocalRigid) :
    Row A p.asC q.asC r.asC ∨ Row A q.asC p.asC r.asC ∨
    Row A q.asC r.asC p.asC ∨ Row A r.asC q.asC p.asC ∨
    Row A r.asC p.asC q.asC ∨ Row A p.asC r.asC q.asC := by
  rcases h.marked hl with he|he|he|he|he|he
  · exact .inl (row_of_marked h.first h.second h.third he)
  · exact .inr (.inl (row_of_marked h.second h.first h.third he))
  · exact .inr (.inr (.inl (row_of_marked h.second h.third h.first he)))
  · exact .inr (.inr (.inr (.inl (row_of_marked h.third h.second h.first he))))
  · exact .inr (.inr (.inr (.inr (.inl (row_of_marked h.third h.first h.second he)))))
  · exact .inr (.inr (.inr (.inr (.inr (row_of_marked h.first h.third h.second he)))))

theorem Tight.options (h : Tight A p q r) (hl : LocalRigid) :
    Options A p.asC q.asC r.asC := by
  rcases h.placement hl with he|he|he|he|he|he
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr (.inr he.left))
  · exact .inr (.inr (.inr he.right))
  · exact .inr (.inr (.inl he.right))
  · exact .inr (.inr (.inl he.left))

def AllStars (A : PlanePacking) := ∀ p ∈ A.centers, Star A p

theorem AllStars.initial (hs : AllStars A) (hl : LocalRigid) (hne : A.centers.Nonempty) :
    ∃ x y z, Row A x y z := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨q,r,h⟩ := (hs p hp).start
  rcases h.placement hl with he|he|he|he|he|he <;> exact ⟨_,_,_,he⟩

/-- Every directed short edge has two distinct extensions. -/
theorem AllStars.two (hs : AllStars A) (hl : LocalRigid)
    (hp : toPt x ∈ A.centers) (hq : toPt y ∈ A.centers) (hn : x ≠ y) (hd : ‖y-x‖ < 2) :
    ∃ z w, Options A x y z ∧ Options A x y w ∧ z ≠ w := by
  have hne : toPt x ≠ toPt y := fun h => hn (congrArg Pt.asC h)
  have hd' : len (toPt x) (toPt y) < 2 := by
    rw [len,d2_complex,asC_toPt,asC_toPt,Real.sqrt_sq (norm_nonneg _)]
    exact hd
  obtain ⟨r,h⟩ := (hs _ hp).near _ hq hne hd'
  obtain ⟨s,g⟩ := (hs _ hq).near _ hp hne.symm (by rw [len_symm]; exact hd')
  refine ⟨r.asC,s.asC,h.options hl,(g.options hl).swap,?_⟩
  intro he
  have e : r = s := congrArg toPt he
  have hg := g.ccw
  rw [← e,turn_rev] at hg
  linarith [h.ccw]

end
end Pessimal.Seven

