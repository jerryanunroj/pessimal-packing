module
public import Certificate.Coordinates

@[expose] public section

/- Closed boxes and weighted inequalities for all real parameters.
The residual area is allowed to be zero. -/
namespace Pessimal.Cert
noncomputable section

structure WeightedBox (oct : Bool) where
  box : Box
  rows : List ℕ
  positive : 0 < budget box.d oct
  passed : bundle ⟨oct,box⟩ rows = true

variable {oct : Bool} {v : Params} {b : Box}

namespace WeightedBox

def Covers (a : List (WeightedBox oct)) (v : Params) : Prop :=
  ∃ u ∈ a, u.box.Holds v

/-- A finite union of terminal boxes suffices for a checked subtree.
Even an endpoint exactly on a split is covered. -/
theorem of_tree (t : Tree) (h : check oct t b = true) :
    ∃ a : List (WeightedBox oct), ∀ v, Feasible oct v → b.Holds v → Covers a v := by
  induction t generalizing b with
  | empty =>
    refine ⟨[],fun v hv hb => ?_⟩
    have he := hb.tight hv
    have hp := budget_pos hv he.d
    simp only [check,he.nonempty,Bool.false_or,decide_eq_true_eq,not_le.mpr hp] at h
  | leaf ws =>
    by_cases hp : 0 < budget (b.tight oct).d oct
    · exact ⟨[⟨b.tight oct,ws,hp,h⟩],fun _ hv hb => ⟨_,List.mem_singleton_self _,hb.tight hv⟩⟩
    · exact ⟨[],fun _ hv hb => (hp (budget_pos hv (hb.tight hv).d)).elim⟩
  | fork j l r il ir =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨a,ha⟩ := il h.1
    obtain ⟨d,hd⟩ := ir h.2
    refine ⟨a ++ d,fun v hv hb => ?_⟩
    obtain ⟨c,hc⟩ := (hb.tight hv).split j
    cases c with
    | true =>
      obtain ⟨u,hu,he⟩ := ha v hv hc
      exact ⟨u,List.mem_append_left _ hu,he⟩
    | false =>
      obtain ⟨u,hu,he⟩ := hd v hv hc
      exact ⟨u,List.mem_append_right _ hu,he⟩

end WeightedBox

theorem Covered.tree (h : Covered oct b) : ∃ t, check oct t b = true := by
  induction h with
  | direct _ t ht => exact ⟨t,ht⟩
  | fork _ j _ _ il ir =>
    obtain ⟨l,hl⟩ := il
    obtain ⟨r,hr⟩ := ir
    exact ⟨.fork j l r,by simp only [check,hl,hr,Bool.and_self]⟩

theorem Covered.boxes (h : Covered oct b) :
    ∃ a : List (WeightedBox oct), ∀ v, Feasible oct v → b.Holds v →
      WeightedBox.Covers a v := by
  obtain ⟨t,ht⟩ := h.tree
  exact WeightedBox.of_tree t ht

/-- A single finite list of weighted boxes covers each entire parameter
range. No four-point determinant restriction is needed. -/
theorem Verified.finite_coverage (h : Verified) (oct : Bool) :
    ∃ a : List (WeightedBox oct), ∀ v, Feasible oct v → WeightedBox.Covers a v := by
  cases oct with
  | true =>
    obtain ⟨a,ha⟩ := h.1.boxes
    exact ⟨a,fun v hv => ha v hv hv.roots8⟩
  | false =>
    choose a ha using fun i : Fin 16 => (h.2 i).boxes
    refine ⟨(List.finRange 16).flatMap a,fun v hv => ?_⟩
    obtain ⟨i,hi⟩ := hv.roots12
    obtain ⟨u,hu,hb⟩ := ha i v hv hi
    exact ⟨u,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hu⟩,hb⟩

end
end Pessimal.Cert
