module

public import KernelH.Slopes

@[expose] public section

/- The exceptional pure powers. Substitution of the model data into the
   minimum gives an identity in u and v, reduced by v²=1-u² and the cubic. -/
namespace Heptagon.ShortEdge
noncomputable section
open Real

private theorem model_identity :
    -16*critical + T 2*(2*m)^2 +
      (T 3*(m+d+2*C)^2-L 3*(m-d-2*C)^2) +
      (T 2*(d-2*C+m)^2-L 2*(d-2*C-m)^2) = 0 := by
  have hs : 0 < sin (3*t) := by linarith [sin3_bounds]
  have hT : T 3 = (1-cos (3*t))/sin (3*t) := (eq_div_iff hs.ne').mpr T_three
  have hL : L 3 = (1+cos (3*t))/sin (3*t) := (eq_div_iff hs.ne').mpr L_three
  have hc : cos (3*t) = 2*u^2-u-1/2 := by
    rw [cos_three_mul,show cos t = u from rfl]
    linarith [u_cubic]
  have hh : 0 < 4*u^2-1 := by linarith [u2_bounds.1]
  have hu := u_pos
  have hv := v_pos
  rw [T_two,L_two,hT,hL,sin_3t,hc,C_eq]
  unfold m critical Y d
  have hh' : u^2*4-1 ≠ 0 := by linarith
  field_simp [hh']
  linarith only [
    congrArg (fun x : ℝ => (-64*u^6-352*u^5+68*u^4+220*u^3+12*u^2-33*u-25/4)*x) v_sq,
    congrArg (fun x : ℝ => (-24*u^5+40*u^4+63*u^3-30*u^2-151*u/4-25/4)*x) u_cubic]

namespace Fit

theorem base.exact {a b c : Fit} (h : base a b c) : excess a b c = 0 := by
  obtain ⟨ha,hb,hc,hx,hy,hz,ea,eb,ec⟩ := h
  have h₀ : height a.p.z = d := by rw [ha,height,d]; simp [add_comm]
  have h₁ : height b.p.z = m := by rw [height_eq,hfun,w,hb]; simp [m,u]; ring
  have h₂ : height c.p.z = m := by rw [height_eq,hfun,w,hc]; simp [m,u]; ring
  have abit : bit a.b = 1 := by
    unfold act bit at ea
    unfold bit
    split
    · rfl
    next e => rw [ite_eq_right e,zero_mul] at ea; norm_num at ea
  have hw₀ : w a.p.z = 1 := by simp [w,ha]
  have hw₁ : w b.p.z = 0 := by simp [w,hb]
  have hw₂ : w c.p.z = 0 := by simp [w,hc]
  simp only [excess,corner,D,U,h₀,h₁,h₂,k,f,hw₀,hw₁,hw₂,ea,eb,ec,hx,hy,hz,abit,mul_zero]
  rw [ha]
  unfold sg
  split <;> linarith only [model_identity]

theorem model.exact {a b c : Fit} (h : model a b c) : excess a b c = 0 := by
  rcases h with h|h|h
  · exact h.exact
  · rw [← excess_rot]; exact h.exact
  · rw [← excess_rot,← excess_rot]; exact h.exact

def exactHeight (a : Fit) :=
  H (w a.p.z) = height a.p.z ∧ Δ (w a.p.z) = 0

theorem exactHeight_zero {a : Fit} (h : a.p.z = 0) : exactHeight a := by
  simp [exactHeight,H,Δ,w,h,height,m,η]
  ring

theorem exactHeight_one {a : Fit} (h : |a.p.z| = 1) : exactHeight a := by
  rw [exactHeight,height_eq,w,h]
  simp [H,Δ,hfun,m,u]
  ring

theorem base.heights {a b c : Fit} (h : base a b c) :
    exactHeight a ∧ exactHeight b ∧ exactHeight c :=
  ⟨exactHeight_zero h.1,exactHeight_one h.2.1,exactHeight_one h.2.2.1⟩

theorem model.heights {a b c : Fit} (h : model a b c) :
    exactHeight a ∧ exactHeight b ∧ exactHeight c := by
  rcases h with h|h|h
  · exact h.heights
  · exact ⟨h.heights.2.2,h.heights.1,h.heights.2.1⟩
  · exact ⟨h.heights.2.1,h.heights.2.2,h.heights.1⟩

def endpoint (a : Fit) (n : ℕ) := n ≠ 0 ∧ (a.p.x = n ∨ a.p.x = (n:ℝ)+1)

theorem endpoint.exact {a b c : Fit} {n : ℕ} (ha : a.endpoint n)
    (hb : b.exactHeight) (hc : c.exactHeight) : below a b c n = corner a b c := by
  have ht : Tlo n (a.p.x-n) = T a.p.x := by
    rcases ha.2 with h|h <;> simp [h,Tlo,cpol]
  have hl : Lhi n (a.p.x-n) = L a.p.x := by
    rcases ha.2 with h|h <;> simp [h,Lhi,qpol]
  simp only [below,ite_eq_right ha.1,corner,ht,hl,Rbound,D,U,lowD,lowU,hb.1,hc.1,hb.2,hc.2]
  ring

theorem model.poly_zero {a b c : Fit} {n₀ n₁ n₂ : ℕ} (h : model a b c)
    (ha : a.endpoint n₀) (hb : b.endpoint n₁) (hc : c.endpoint n₂) :
    lowerPoly a b c n₀ n₁ n₂ = 0 := by
  obtain ⟨ea,eb,ec⟩ := h.heights
  rw [lowerPoly,ha.exact eb ec,hb.exact ec ea,hc.exact ea eb]
  exact h.exact

end Fit
end
end Heptagon.ShortEdge
