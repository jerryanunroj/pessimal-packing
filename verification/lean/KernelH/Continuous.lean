module

public import KernelH.Pair
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/- The selected normal can jump. For a closed set of transfer values,
take all admissible choices giving a value in the set, then project
along the compact rectangle of offsets. Uniqueness at ties identifies
the resulting closed set with the inverse image under the transfer. -/
namespace Heptagon.ShortEdge
noncomputable section
open Real Set

variable {X : Type*} [TopologicalSpace X]

private theorem closed_same {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    IsClosed {x | Same (a x) (b x)} := by
  have e : {x | Same (a x) (b x)} =
      (fun x => (a x - b x)/(2*t)) ⁻¹' range ((↑) : ℤ → ℝ) := by
    have ht : 2*t ≠ 0 := mul_ne_zero (by norm_num) t_pos.ne'
    ext x
    change (∃ k : ℤ, a x = b x + k*(2*t)) ↔ ∃ k : ℤ, (k:ℝ) = (a x-b x)/(2*t)
    exact exists_congr fun k => by rw [eq_div_iff ht]; constructor <;> intro h <;> linarith
  rw [e]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage ((ha.sub hb).div_const _)

private theorem closed_pick {a b z ε : X → ℝ} (g : Bool) (ha : Continuous a)
    (hb : Continuous b) (hz : Continuous z) (he : Continuous ε) :
    IsClosed {x | Picked (a x) (b x) ⟨g,z x,ε x⟩} := by
  have eq : {x | Picked (a x) (b x) ⟨g,z x,ε x⟩} =
      {x | |z x| ≤ 1 ∧ Same (t*(1+z x)) (b x-a x) ∧
        Same (ε x) (if g then b x else a x) ∧ lo g (z x) ≤ ε x ∧ ε x ≤ hi g (z x)} := by
    ext x
    exact ⟨fun h => ⟨h.unit,h.phase,h.normal,h.offset⟩,
      fun ⟨u,p,n,d⟩ => ⟨u,p,n,d⟩⟩
  rw [eq]
  refine IsClosed.and (isClosed_le hz.abs continuous_const) (IsClosed.and
    (closed_same (by fun_prop) (hb.sub ha)) (IsClosed.and
    (closed_same he ?_) (IsClosed.and (isClosed_le ?_ he) (isClosed_le he ?_))))
  · cases g <;> assumption
  · unfold lo; fun_prop
  · unfold hi; fun_prop

private abbrev Offsets := Icc (-1 : ℝ) 1 × Icc (-t) t

private def candidate (g : Bool) (p : Offsets) : Choice := ⟨g,p.1,p.2⟩

private theorem compact_choice {a b : ℝ} {s : Choice} (h : Picked a b s) :
    ∃ p : Offsets, candidate s.g p = s := by
  have bounds := cone_size s.g h.unit
  have he : s.e ∈ Icc (-t) t := ⟨bounds.1.trans h.offset.1,h.offset.2.trans bounds.2.2.2⟩
  exact ⟨(⟨s.z,abs_le.mp h.unit⟩,⟨s.e,he⟩), rfl⟩

/-- Joint continuity of the short transfer in the length and both angles,
including the ties and the two representatives of a phase endpoint. -/
theorem pair_continuous {l a b : X → ℝ} (hl : Continuous l)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => pair (l x) (a x) (b x)) := by
  rw [continuous_iff_isClosed]
  intro S hS
  let D (g : Bool) := {p : X × Offsets | Picked (a p.1) (b p.1) (candidate g p.2) ∧
    (candidate g p.2).loss (l p.1) ∈ S}
  have hc (g : Bool) : IsClosed (D g) := by
    refine IsClosed.and (closed_pick g (ha.comp continuous_fst) (hb.comp continuous_fst)
      (by fun_prop) (by fun_prop)) (hS.preimage ?_)
    simp only [candidate,Choice.loss,short,w,clip,τ]
    fun_prop
  have eq : (fun x => pair (l x) (a x) (b x)) ⁻¹' S = ⋃ g, Prod.fst '' D g := by
    ext x
    simp only [mem_preimage,mem_iUnion]
    constructor
    · intro hv
      have h := picked (a x) (b x)
      obtain ⟨p,hp⟩ := compact_choice h
      refine ⟨(chosen (a x) (b x)).g,(x,p),?_,rfl⟩
      simp only [D,mem_ofPred_eq,hp]
      exact ⟨h,hv⟩
    · rintro ⟨g,⟨y,p⟩,⟨h,hv⟩,rfl⟩
      rw [pair,(picked _ _).unique h]
      exact hv
  rw [eq]
  exact isClosed_iUnion_of_finite fun g => isClosedMap_fst_of_compactSpace _ (hc g)

/-- Reflection reverses angular signs. Traversing the reflected edge
in reverse order also exchanges the two phases. -/
theorem pair_reflect (l a b : ℝ) : pair l (-b) (-a) = pair l a b := by
  let s := chosen a b
  have h : Picked a b s := picked _ _
  have k : Picked (-b) (-a) ⟨!s.g,s.z,-s.e⟩ := by
    refine ⟨h.unit,?_,?_,?_⟩
    · rw [show -a - -b = b - a by ring]
      exact h.phase
    · have e := h.normal.neg
      rcases Bool.eq_false_or_eq_true s.g with hg|hg <;> simpa [hg] using e
    · have e := h.offset
      simp only [mem_Icc,lo,hi,sg_not] at e ⊢
      constructor <;> linarith
  rw [pair,(picked _ _).unique k]
  simp only [Choice.loss,sin_neg,mul_neg,short_flip]
  rfl

end
end Heptagon.ShortEdge
