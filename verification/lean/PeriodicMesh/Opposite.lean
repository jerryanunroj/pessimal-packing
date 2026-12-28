module

public import PeriodicMesh.Acute
public import PeriodicMesh.Pairing

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

open Real

private theorem cosine_at (h : 0 < Heptagon.turn q r p) :
    d2 q r + d2 r p - d2 p q = 2 * (len q r * len r p * cos (theta q r p)) := by
  rw [cos_theta h,inner_sq,d2_symm r q,d2_symm q p]

/-- Empty circumdisks imply the opposite-angle test on each edge.
The second face is allowed to be any incident counterclockwise triangle
on the far side of the edge. -/
theorem Face.opposite_angles (h : Face A p q r) (hs : s ∈ A.centers)
    (ht : 0 < Heptagon.turn q p s) : theta q r p + theta p s q ≤ π := by
  have hu := h.rotate.direct
  have hv := ccw ht
  have ha := theta_range hu
  have hb := theta_range hv
  have he := edge_excess p q r s
  rw [cosine_at hu,d2_symm p q,cosine_at hv,← turn_cycle p q r,← turn_cycle q p s,
    ← sin_theta hu,← sin_theta hv] at he
  have hsin : 0 ≤ Real.sin (theta q r p + theta p s q) := by
    obtain ⟨e₁,e₂,_⟩ := turn_ne hu
    obtain ⟨e₃,e₄,_⟩ := turn_ne hv
    have hl := mul_pos (mul_pos (len_pos e₁) (len_pos e₂)) (mul_pos (len_pos e₃) (len_pos e₄))
    apply nonneg_of_mul_nonneg_left _ hl
    rw [Real.sin_add]
    linarith only [he,h.excess_nonneg hs]
  by_contra! hn
  have hw : 0 < Real.sin (theta q r p + theta p s q - π) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hn]) (by linarith only [ha.2,hb.2])
  rw [Real.sin_sub_pi] at hw
  exact (neg_pos.mp hw).not_ge hsin

namespace Triangulation.Enumeration

variable {T : Triangulation A a b} {M : Mesh A a b n} {e f : Fin n × Fin 3}

theorem twin_iff (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) : M.twin e = f ↔ ∃ k,
      liftPt a b k (M.x f) = M.y e ∧ liftPt a b k (M.y f) = M.x e := by
  constructor
  · rintro rfl
    exact M.reverse e
  rintro ⟨k,hk,hk'⟩
  obtain ⟨l,hl,hl'⟩ := M.reverse e
  change liftPt a b l (M.x (M.twin e)) = M.y e at hl
  change liftPt a b l (M.y (M.twin e)) = M.x e at hl'
  have hf := (h.chosen f).lift hp k
  have hg := (h.chosen (M.twin e)).lift hp l
  rw [hk,hk'] at hf
  rw [hl,hl'] at hg
  have eq {p q : Pt} (he : liftPt a b l p = liftPt a b k q) :
      liftPt a b (-k+l) p = q := by
    rw [← Seven.liftPt_comp,he,Seven.liftPt_comp,neg_add_cancel,Seven.liftPt_zero]
  exact h.unique (eq (hl.trans hk.symm)) (eq (hl'.trans hk'.symm)) (eq (hg.unique hf hSat))

theorem involutive (h : T.Enumeration M) (hp : Seven.Periods A a b)
    (hSat : Saturated H (copies A)) : Function.Involutive M.twin := by
  intro e
  obtain ⟨k,hx,hy⟩ := (h.twin_iff hp hSat (e := e)).mp rfl
  refine (h.twin_iff hp hSat).mpr ⟨-k,?_,?_⟩
  · rw [← hy,Seven.liftPt_comp,neg_add_cancel,Seven.liftPt_zero]
  · rw [← hx,Seven.liftPt_comp,neg_add_cancel,Seven.liftPt_zero]

end Triangulation.Enumeration

theorem Mesh.no_fixed (M : Mesh A a b n) (e : Fin n × Fin 3) : M.twin e ≠ e := by
  intro he
  obtain ⟨k,hx,hy⟩ := M.reverse e
  rw [he] at hx hy
  have ha := congrArg Pt.x hx
  have hb := congrArg Pt.x hy
  have hc := congrArg Pt.y hx
  have hd := congrArg Pt.y hy
  simp only [liftPt,toPt,Pt.asC,Complex.add_re,Complex.add_im] at ha hb hc hd
  exact (turn_ne (M.face e).direct).1 (Pt.ext (by unfold Mesh.x Mesh.y; linarith only [ha,hb])
    (by unfold Mesh.x Mesh.y; linarith only [hc,hd]))

end
end Pessimal.Averaging.H7
