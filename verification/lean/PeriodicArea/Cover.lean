module

public import PeriodicArea.Measure
public import PeriodicArea.Plane
public import PeriodicMesh.Basic

@[expose] public section

/- The closed translated faces form a closed set, and the reverse
edge at every dart makes it open away from the countable vertex set. -/
namespace Pessimal.Averaging.H7.PeriodicArea
noncomputable section
open Set Filter Topology MeasureTheory Cap
open Heptagon hiding Family densityOf turn det
open Seven (liftPt liftPt_asC liftPt_comp liftPt_turn)

variable {A : PlanePacking} {a b : ℂ} {n : ℕ}

def piece (M : Mesh A a b n) (f : Fin n) :=
  tri (M.points f 0).asC (M.points f 1).asC (M.points f 2).asC

def fullPiece (M : Mesh A a b n) (f : Fin n) :=
  solid (M.points f 0).asC (M.points f 1).asC (M.points f 2).asC

def unionSet (M : Mesh A a b n) :=
  periodicSet a b (⋃ f, fullPiece M f)

def vertices (M : Mesh A a b n) : Set ℂ :=
  range (fun j : Fin n × Fin 3 × ℤ × ℤ => (liftPt a b j.2.2 (M.points j.1 j.2.1)).asC)

variable (M : Mesh A a b n)

theorem in_union {x : ℂ} : x ∈ unionSet M ↔
    ∃ f k, x ∈ translate (periodVec a b k) (fullPiece M f) := by
  simp only [unionSet,periodicSet,translate,image_iUnion,mem_iUnion]
  exact exists_comm

private theorem represent (e : Fin n × Fin 3) :
    solid (M.x e).asC (M.y e).asC (M.z e).asC = fullPiece M e.1 := by
  obtain ⟨f,i⟩ := e
  let p := (M.points f 0).asC
  let q := (M.points f 1).asC
  let r := (M.points f 2).asC
  fin_cases i
  · rfl
  · exact solid_rotate p q r
  · exact (solid_rotate r p q).symm

theorem occurs (e : Fin n × Fin 3) (k : ℤ × ℤ) :
    solid (liftPt a b k (M.x e)).asC (liftPt a b k (M.y e)).asC
      (liftPt a b k (M.z e)).asC ⊆ unionSet M := by
  rw [liftPt_asC,liftPt_asC,liftPt_asC,solid_shift,represent]
  exact fun _ hx => (in_union M).mpr ⟨_,_,hx⟩

theorem neighbor (e : Fin n × Fin 3) (k : ℤ × ℤ) :
    ∃ d, 0 < side (liftPt a b k (M.y e)).asC (liftPt a b k (M.x e)).asC d ∧
      solid (liftPt a b k (M.y e)).asC (liftPt a b k (M.x e)).asC d ⊆ unionSet M := by
  obtain ⟨m,h₁,h₂⟩ := M.reverse e
  change liftPt a b m (M.x (M.twin e)) = M.y e at h₁
  change liftPt a b m (M.y (M.twin e)) = M.x e at h₂
  rw [← h₁,← h₂,liftPt_comp,liftPt_comp]
  refine ⟨(liftPt a b (k+m) (M.z (M.twin e))).asC,?_,occurs M _ _⟩
  have h := (M.face (M.twin e)).direct
  rw [← liftPt_turn a b (k+m)] at h
  exact h

private theorem side_pos {p q r : Pt} (h : 0 < Heptagon.turn p q r) :
    0 < side p.asC q.asC r.asC := h

private theorem neighborhood (x : ℂ) (hx : x ∈ unionSet M) (hv : x ∉ vertices M) :
    x ∈ interior (unionSet M) := by
  obtain ⟨f,k,hf⟩ := (in_union M).mp hx
  have hne (j : Fin 3) : x ≠ (liftPt a b k (M.points f j)).asC :=
    fun e => hv ⟨(f,j,k),e.symm⟩
  have h := (M.valid f).direct
  rw [← liftPt_turn a b k] at h
  have hx' : x ∈ solid (liftPt a b k (M.points f 0)).asC
      (liftPt a b k (M.points f 1)).asC (liftPt a b k (M.points f 2)).asC := by
    rw [liftPt_asC,liftPt_asC,liftPt_asC,solid_shift]
    exact hf
  exact filled (side_pos h) hx' (hne 0) (hne 1) (hne 2) (occurs M (f,0) k)
    (neighbor M (f,0) k) (neighbor M (f,1) k) (neighbor M (f,2) k)

private theorem union_positive (hne : Nonempty (Fin n)) : 0 < volume (unionSet M) := by
  obtain ⟨f⟩ := hne
  have h := (M.valid f).direct
  rw [← liftPt_turn a b 0] at h
  exact (solid_positive (side_pos h)).trans_le (measure_mono (occurs M (f,0) 0))

/-- Repeated open faces cover almost every point. This uses only the
periods and reverse edges. It does not require uniqueness of the faces. -/
theorem coverage (hp : det a b ≠ 0) (hne : Nonempty (Fin n)) :
    ∀ᵐ x : ℂ ∂volume, ∃ f k, x ∈ translate (periodVec a b k) (piece M f) := by
  have hc : IsClosed (unionSet M) :=
    periodic_closed hp (isCompact_iUnion fun f => solid_compact (M.valid f).direct)
  have hu := connected_cover hc (show (vertices M).Countable from countable_range _)
    (neighborhood M) (union_positive M hne)
  have hg : ∀ᵐ x : ℂ ∂volume, ∀ f k, x ∈ translate (periodVec a b k) (fullPiece M f) →
      x ∈ translate (periodVec a b k) (piece M f) := by
    apply ae_all_iff.mpr
    intro f
    apply ae_all_iff.mpr
    intro k
    have h := (M.valid f).direct
    rw [← liftPt_turn a b k] at h
    have he : translate (periodVec a b k) (fullPiece M f) =ᵐ[volume]
        translate (periodVec a b k) (piece M f) := by
      rw [fullPiece,piece,← solid_shift,← tri_shift]
      exact solid_ae h
    filter_upwards [he] with x hx hxf
    exact hx.mp hxf
  filter_upwards [hu,hg] with x hx hg'
  obtain ⟨f,k,hf⟩ := (in_union M).mp hx
  exact ⟨f,k,hg' f k hf⟩

theorem piece_area (f : Fin n) : area (piece M f) = M.size f := by
  have ht := (M.valid f).direct
  rw [piece,Mesh.size,eq_div_iff two_ne_zero,mul_comm,tri_area]
  exact abs_of_pos ht

end
end Pessimal.Averaging.H7.PeriodicArea
