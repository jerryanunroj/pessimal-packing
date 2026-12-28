module
public import Certificate.Coverage

@[expose] public section

namespace Pessimal.Cert
noncomputable section

variable {K : Set ℂ} {v : Params} {oct : Bool}

theorem signed_nonneg {x y : ℝ} (h : |x| ≤ y) (i : Bool) : 0 ≤ y + sign i*x := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  cases i <;> simp [sign] <;> linarith

namespace Marked

theorem turn_x (h : Marked K false v) (i j : Bool) :
    (v.s+sign i*v.x) * (v.r+sign j*v.b) ≤ (1/2+sign i*v.a)*(v.s+sign j*v.y) := by
  cases i <;> cases j
  · have t := h.oriented 6 (by decide) 8 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith
  · have t := h.oriented 10 (by decide) 0 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith
  · have t := h.oriented 4 (by decide) 6 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith
  · have t := h.oriented 0 (by decide) 2 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith

theorem turn_y (h : Marked K false v) (i j : Bool) :
    (v.s+sign i*v.y) * (v.r+sign j*v.h) ≤ (1/2+sign i*v.c)*(v.s+sign j*v.x) := by
  cases i <;> cases j
  · have t := h.oriented 7 (by decide) 9 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith
  · have t := h.oriented 3 (by decide) 5 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith
  · have t := h.oriented 9 (by decide) 11 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith
  · have t := h.oriented 1 (by decide) 3 (by decide) (by decide) (by decide)
    norm_num [Params.edge, Params.point, Params.point12, nverts, Params.s, Params.r, sign, det] at t ⊢
    linarith

theorem feasible (h : Marked K oct v)
    (hs : -1 < v.spare oct * (625*(Q:ℝ)*Q)) : Feasible oct v := by
  refine ⟨?_,?_,h.pos,h.order,h.span,hs,h.eight,?_⟩
  · cases oct
    · norm_num [Params.spare,Params.poly,Q] at hs
      by_contra! hlow
      have he : 0 ≤ (579/400-v.d)*(88/25 - 579/400 - v.d) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · linarith [(h.eight rfl).1]
  · cases oct
    · linarith [(h.twelve rfl).1]
    · norm_num [Params.spare,Params.poly,Q] at hs
      by_contra! hhigh
      have he : 0 ≤ (v.d-9/4)*(v.d+9/4-38/25) := mul_nonneg (by linarith) (by linarith)
      linarith
  · intro he
    subst oct
    obtain ⟨hd,ha,hb,hc,hh⟩ := h.twelve rfl
    have x : |v.x| ≤ v.s := by rw [abs_of_nonneg (h.pos.trans h.order)]; exact h.span
    have y : |v.y| ≤ v.s := by rw [abs_of_nonneg h.pos]; exact h.order.trans h.span
    exact ⟨hd.le,ha,hc,
      ⟨hb,fun i j => ⟨signed_nonneg x i,signed_nonneg hb j,signed_nonneg ha i,
        signed_nonneg y j,h.turn_x i j⟩⟩,
      ⟨hh,fun i j => ⟨signed_nonneg y i,signed_nonneg hh j,signed_nonneg hc i,
        signed_nonneg x j,h.turn_y i j⟩⟩⟩

end Marked
end
end Pessimal.Cert
