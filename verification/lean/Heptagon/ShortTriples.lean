module

public import Heptagon.ContactCoordinates

@[expose] public section

/- The global short-edge problem, before choosing marks, normal
   sectors or phase representatives. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

structure DirectTriple (A B C : Set ℂ) : Prop where
  first : UnitCopy A
  second : UnitCopy B
  third : UnitCopy C
  ab : Disjoint (interior A) (interior B)
  bc : Disjoint (interior B) (interior C)
  ca : Disjoint (interior C) (interior A)
  direct : 0 < twice A B C

/-- The inequalities are closed, including the endpoint 2.09. -/
structure ShortTriple (A B C : Set ℂ) : Prop extends DirectTriple A B C where
  fst : length A B ≤ cut
  snd : length B C ≤ cut
  trd : length C A ≤ cut

/-- Pairwise contact of the filled sets, with no length, score,
    or optimality hypothesis. -/
structure ContactTriple (A B C : Set ℂ) : Prop extends DirectTriple A B C where
  meet₀ : (A ∩ B).Nonempty
  meet₁ : (B ∩ C).Nonempty
  meet₂ : (C ∩ A).Nonempty

/-- The objective of the variation problem. It always uses F,
    including on a side of length M. -/
def shortObjective (A B C : Set ℂ) :=
  Pessimal.area (triangle A B C) + shortTransfer A B + shortTransfer B C + shortTransfer C A

/-- Compete against every triple, allowing all orientations to vary. -/
structure ShortMinimum (A B C : Set ℂ) : Prop extends ShortTriple A B C where
  least : ∀ D E F, ShortTriple D E F → shortObjective A B C ≤ shortObjective D E F

structure Choices (A B C : Set ℂ) (a b c : Choice) : Prop where
  ab : Selection A B a.g a.z a.e
  bc : Selection B C b.g b.z b.e
  ca : Selection C A c.g c.z c.e

def coordinates (A B C : Set ℂ) (a b c : Choice) : Tri :=
  ⟨ray A B a,ray B C b,ray C A c,displacement A B,displacement B C,displacement C A⟩

variable {A B C : Set ℂ} {a b c : Choice}

theorem DirectTriple.rot (h : DirectTriple A B C) : DirectTriple B C A :=
  ⟨h.second,h.third,h.first,h.bc,h.ca,h.ab,Heptagon.ccw h.direct⟩

theorem ContactTriple.rot (h : ContactTriple A B C) : ContactTriple B C A :=
  ⟨h.toDirectTriple.rot,h.meet₁,h.meet₂,h.meet₀⟩

theorem ContactTriple.short (h : ContactTriple A B C) : ShortTriple A B C := by
  have le : (2:ℝ) ≤ cut := by norm_num [cut]
  exact ⟨h.toDirectTriple,(length_of_meet h.first h.second h.meet₀).trans le,
    (length_of_meet h.second h.third h.meet₁).trans le,
    (length_of_meet h.third h.first h.meet₂).trans le⟩

theorem DirectTriple.choices (h : DirectTriple A B C) : ∃ a b c, Choices A B C a b c := by
  obtain ⟨ga,za,ea,ha⟩ := selection_exists h.first h.second
  obtain ⟨gb,zb,eb,hb⟩ := selection_exists h.second h.third
  obtain ⟨gc,zc,ec,hc⟩ := selection_exists h.third h.first
  exact ⟨⟨ga,za,ea⟩,⟨gb,zb,eb⟩,⟨gc,zc,ec⟩,ha,hb,hc⟩

theorem Choices.rot (s : Choices A B C a b c) : Choices B C A b c a :=
  ⟨s.bc,s.ca,s.ab⟩

theorem DirectTriple.area (h : DirectTriple A B C) :
    Pessimal.area (triangle A B C) = cross (displacement A B) (displacement B C) / 2 := by
  have hh := twice_area A B C
  rw [abs_of_pos h.direct,twice_eq] at hh
  rw [displacement,displacement,vec_turn]
  linarith

theorem ShortTriple.good (h : ShortTriple A B C) (s : Choices A B C a b c) :
    (coordinates A B C a b c).Good (normalAngle A) (normalAngle B) (normalAngle C) ∧
    (coordinates A B C a b c).score = shortObjective A B C := by
  have hx := physical (s:=a) h.first h.second h.ab h.fst s.ab
  have hy := physical (s:=b) h.second h.third h.bc h.snd s.bc
  have hz := physical (s:=c) h.third h.first h.ca h.trd s.ca
  refine ⟨⟨hx.source,hy.source,hz.source,hx.fits,hy.fits,hz.fits,vec_closed _ _ _,?_⟩,?_⟩
  · exact (vec_turn _ _ _).symm ▸ h.direct.le
  · simp only [Tri.score,coordinates,shortObjective,h.area,hx.paid,hy.paid,hz.paid]

/-- Realize any feasible point of the linear sectors by a geometric
    triple in the original optimization problem. Translation places
    the first center at the origin. -/
theorem realize_triple {r : Tri} {α β γ : ℝ} (h : r.Good α β γ) :
    ∃ A B C, ShortTriple A B C ∧ shortObjective A B C = r.score := by
  let p : Pt := origin
  let q : Pt := ⟨r.X.1,r.X.2⟩
  let w : Pt := ⟨-r.Z.1,-r.Z.2⟩
  have ex : vec p q = r.X := by simp [vec,p,q,origin]
  have ez : vec w p = r.Z := by simp [vec,p,w,origin]
  have ey : vec q w = r.Y := by
    have he := vec_closed p q w
    rw [ex,ez] at he
    exact add_left_cancel (add_right_cancel (he.trans h.closed.symm))
  let A := closedCopy α p
  let B := closedCopy β q
  let C := closedCopy γ w
  have ea : A = closedCopy α p := rfl
  have eb : B = closedCopy β q := rfl
  have ec : C = closedCopy γ w := rfl
  have ha : UnitCopy A := unitCopy_iff.mpr ⟨p,α,ea⟩
  have hb : UnitCopy B := unitCopy_iff.mpr ⟨q,β,eb⟩
  have hc : UnitCopy C := unitCopy_iff.mpr ⟨w,γ,ec⟩
  obtain ⟨hab,hx,fx⟩ := realize_beam ea eb h.first (ex.symm ▸ h.fst)
  obtain ⟨hbc,hy,fy⟩ := realize_beam eb ec h.second (ey.symm ▸ h.snd)
  obtain ⟨hca,hz,fz⟩ := realize_beam ec ea h.third (ez.symm ▸ h.trd)
  have px : displacement A B = r.X := by
    rw [displacement,(ha.parameters ea).1,(hb.parameters eb).1,ex]
  have py : displacement B C = r.Y := by
    rw [displacement,(hb.parameters eb).1,(hc.parameters ec).1,ey]
  have direct : 0 < twice A B C := by
    rw [twice_eq,← vec_turn]
    change 0 < cross (displacement A B) (displacement B C)
    rw [px,py]
    exact h.pos
  have hd : DirectTriple A B C := ⟨ha,hb,hc,hab,hbc,hca,direct⟩
  refine ⟨A,B,C,⟨hd,hx,hy,hz⟩,?_⟩
  rw [shortObjective,hd.area,px,py,fx,fy,fz,ex,ey,ez,Tri.score]

end
end Pessimal.Seven.Three
