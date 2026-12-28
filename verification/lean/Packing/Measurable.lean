module

public import Packing.Family
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/- Arbitrary packing families in the density definition are countable
and locally finite. In particular all their observed unions are measurable. -/
namespace Pessimal.Family
noncomputable section
open Set Metric Filter Topology MeasureTheory

variable {K : Set ℂ} {S : Set (Set ℂ)}

theorem countable (h : Family K S) (hK : Body K) : S.Countable := by
  apply h.2.countable_of_isOpen (fun _ _ => isOpen_interior)
  intro A hA
  obtain ⟨e,rfl⟩ := h.1 A hA
  rw [← show e '' interior K = interior (e '' K) from e.toHomeomorph.image_interior K]
  exact hK.interior_nonempty.image _

theorem finite_meeting (h : Family K S) (hK : Body K) (x : ℂ) (R : ℝ) :
    {A : S | ((A : Set ℂ) ∩ closedBall x R).Nonempty}.Finite := by
  obtain ⟨c,hc⟩ := hK.interior_nonempty
  obtain ⟨r,hr,hb⟩ := isOpen_iff.mp isOpen_interior c hc
  obtain ⟨D,hD⟩ := hK.compact.isBounded.subset_closedBall c
  obtain ⟨T,hT,ht⟩ := totallyBounded_iff.mp (isCompact_closedBall x (R+D)).totallyBounded r hr
  let V := {A : S | ((A : Set ℂ) ∩ closedBall x R).Nonempty}
  have hex (A : V) : ∃ y : T, y.val ∈ interior A.val.val := by
    obtain ⟨e,he⟩ := h.1 A.val.val A.val.property
    obtain ⟨p,hp,hx⟩ := A.property
    rw [← he] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    have hq' := hD hq
    have hm : e c ∈ closedBall x (R+D) := by
      rw [mem_closedBall] at hx hq' ⊢
      have hii := dist_triangle (e c) (e q) x
      rw [e.dist_eq,dist_comm c q] at hii
      linarith only [hx,hq',hii]
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (ht hm)
    refine ⟨⟨y,hy⟩,?_⟩
    rw [← he,← show e '' interior K = interior (e '' K) from e.toHomeomorph.image_interior K]
    apply image_mono hb
    rw [e.image_ball]
    exact mem_ball.mpr ((dist_comm _ _).trans_lt (mem_ball.mp hy'))
  choose f hf using hex
  have hi : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    apply Subtype.ext
    by_contra hn
    have hA := hf A
    rw [he] at hA
    exact disjoint_left.mp (h.2 A.val.property B.val.property hn) hA (hf B)
  have : Finite T := finite_coe_iff.mpr hT
  exact finite_coe_iff.mp (Finite.of_injective f hi)

theorem locally_finite (h : Family K S) (hK : Body K) :
    LocallyFinite (fun A : S => (A : Set ℂ)) :=
  fun x => ⟨closedBall x 1,closedBall_mem_nhds _ one_pos,h.finite_meeting hK x 1⟩

theorem closed_union (h : Family K S) (hK : Body K) : IsClosed (⋃₀ S) := by
  rw [sUnion_eq_iUnion]
  apply (h.locally_finite hK).isClosed_iUnion
  intro A
  obtain ⟨e,he⟩ := h.1 A A.property
  rw [← he]
  exact (hK.compact.image e.continuous).isClosed

theorem measurable_window (h : Family K S) (hK : Body K) (c : ℂ) (R : ℝ) :
    MeasurableSet (closedBall c R ∩ ⋃₀ S) :=
  (isClosed_closedBall.inter (h.closed_union hK)).measurableSet

end
end Pessimal.Family
