module

public import KernelH.Vector

@[expose] public section
namespace Heptagon.ShortEdge
noncomputable section
open Real

/-- Prescribed normal coordinates of the two ends of an edge. -/
structure Balanced (a : Fit) (u P Q : Vec) : Prop where
  left : dot u P = -a.U/2
  right : dot u Q = a.D/2

namespace Balanced

variable {a b c : Fit} {u v w P Q R A B C : Vec}

theorem height_eq (h : Balanced a u P Q) : dot u (Q-P) = height a.p.z := by
  rw [dot_sub,h.left,h.right,Fit.U,Fit.D]
  ring

theorem side (h : Balanced a u P Q) (hu : dot u u = 1) :
    8*cross P Q + 16*a.k*cross u (Q-P) = -4*(a.U*cross u P+a.D*cross u Q) := by
  rw [cross_resolve u P Q hu,h.left,h.right,cross_sub,Fit.U,Fit.D]
  ring

theorem coordinates (h : Joint a.p v w) (hv : dot v v = 1) (hw : dot w w = 1)
    (b' : Balanced b v Q R) (c' : Balanced c w R P) :
    2*sin (t*a.p.x)*cross v R = cos (t*a.p.x)*b.D-c.U ∧
    2*sin (t*a.p.x)*cross w R = cos (t*a.p.x)*c.U-b.D := by
  have hb := dot_resolve v w R hv
  have hc := dot_resolve w v R hw
  rw [b'.right,c'.left,h.cosine,h.sine] at hb
  rw [b'.right,c'.left,dot_symm w v,cross_rev w v,h.cosine,h.sine] at hc
  exact ⟨by linarith,by linarith⟩

theorem vertex (h : Joint a.p v w) (hv : dot v v = 1) (hw : dot w w = 1)
    (b' : Balanced b v Q R) (c' : Balanced c w R P) :
    Fit.corner a b c = -4*(b.D*cross v R+c.U*cross w R) := by
  obtain ⟨h₁,h₂⟩ := coordinates h hv hw b' c'
  have ht := T_sin h.positive h.upper
  have hl := L_sin h.positive h.upper
  apply mul_right_cancel₀ (sin_angle h.positive h.upper).ne'
  unfold Fit.corner
  linarith only [congrArg (fun z => z*(b.D+c.U)^2) ht,
    congrArg (fun z => z*(b.D-c.U)^2) hl,
    congrArg (fun z => z*b.D) h₁,congrArg (fun z => z*c.U) h₂]

theorem value (ha : Joint a.p v w) (hb : Joint b.p w u) (hc : Joint c.p u v)
    (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (a' : Balanced a u P Q) (b' : Balanced b v Q R) (c' : Balanced c w R P) :
    16*(cross (Q-P) (R-Q)/2 + a.k*cross u (Q-P) + b.k*cross v (R-Q) +
      c.k*cross w (P-R) + a.f+b.f+c.f-critical) = Fit.excess a b c := by
  rw [Fit.excess,vertex ha hv hw b' c',vertex hb hw hu c' a',vertex hc hu hv a' b']
  have eq : cross (Q-P) (R-Q) = cross P Q + cross Q R + cross R P := by
    rw [sub_cross,cross_sub,cross_sub,cross_self,cross_rev P R]
    ring
  rw [eq]
  linarith only [a'.side hu,b'.side hv,c'.side hw]

theorem velocity (h : Balanced a u P Q) (hu : dot u u = 1) (hA : dot u A = 0) :
    cross (P+Q) A = -2*a.k*cross u A := by
  rw [cross_resolve u (P+Q) A hu,hA,dot_add,h.left,h.right,Fit.U,Fit.D]
  ring

theorem variation (h : A+B+C=0) :
    cross (Q-P) B + cross A (R-Q) =
    cross (P+Q) A + cross (Q+R) B + cross (R+P) C := by
  have hc : C = -(A+B) := eq_neg_of_add_eq_zero_right h
  rw [hc]
  simp only [sub_cross,cross_sub,add_cross,cross_neg,cross_add,cross_rev A R,cross_rev A Q]
  ring

theorem difference (P Q R : Vec) (ha : Joint a.p v w) (hb : Joint b.p w u)
    (hc : Joint c.p u v) (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (a' : Balanced a u P Q) (b' : Balanced b v Q R) (c' : Balanced c w R P)
    (hA : dot u A = 0) (hB : dot v B = 0) (hC : dot w C = 0) (h : A+B+C=0) :
    16*(cross (Q-P+A) (R-Q+B)/2 + a.k*cross u (Q-P+A) + b.k*cross v (R-Q+B) +
      c.k*cross w (P-R+C) + a.f+b.f+c.f-critical) = Fit.excess a b c + 8*cross A B := by
  rw [← value ha hb hc hu hv hw a' b' c',add_cross,cross_add,cross_add,cross_add,
    cross_add,cross_add]
  have eq := variation (P:=P) (Q:=Q) (R:=R) h
  rw [a'.velocity hu hA,b'.velocity hv hB,c'.velocity hw hC] at eq
  linarith only [eq]

end Balanced

/-- A closed infinitesimal variation along the three tangent directions
    has nonnegative signed area, vanishing only for zero velocities. -/
theorem tangent_area {u v w A B C : Vec} (hu : dot u u = 1) (hv : dot v v = 1)
    (ha : 0 < cross v w) (hb : 0 < cross w u) (hc : 0 < cross u v)
    (hA : dot u A = 0) (hB : dot v B = 0) (hC : dot w C = 0) (h : A+B+C=0) :
    0 ≤ cross A B ∧ (cross A B ≤ 0 → A = 0) := by
  have h₁ : A = cross u A • perp u := by simpa [hA] using resolve u A hu
  have h₂ : B = cross v B • perp v := by simpa [hB] using resolve v B hv
  have h₃ : cross A B = cross u A * cross v B * cross u v := by
    calc
      _ = cross (cross u A • perp u) (cross v B • perp v) := congrArg₂ cross h₁ h₂
      _ = _ := by simp; ring
  have eq := congrArg (dot w) h
  simp only [dot_add,hC,add_zero,dot_zero] at eq
  have h₄ : cross v B * cross v w = cross u A * cross w u := by
    have hu' := congrArg (dot w) h₁
    have hv' := congrArg (dot w) h₂
    rw [dot_smul,dot_perp] at hu'
    rw [dot_smul,dot_perp,cross_rev w v] at hv'
    linarith
  have val : cross A B * cross v w = cross u A ^ 2 * cross w u * cross u v := by
    rw [h₃]
    linarith only [congrArg (fun z => z*cross u A*cross u v) h₄]
  constructor
  · exact nonneg_of_mul_nonneg_left (val.ge.trans' (by positivity)) ha
  intro hn
  have h₅ : cross u A = 0 := by
    by_contra hne
    have hpos := mul_pos (mul_pos (sq_pos_of_ne_zero hne) hb) hc
    exact (mul_nonpos_of_nonpos_of_nonneg hn ha.le).not_gt (val.trans_gt hpos)
  simpa [h₅] using h₁

/-- Sixteen times the excess, with an affine transfer on each side. -/
def affineCost (a b c : Fit) (u v w X Y Z : Vec) :=
  16*(cross X Y/2 + a.k*cross u X + b.k*cross v Y + c.k*cross w Z +
    a.f+b.f+c.f-critical)

/-- The unique minimizing edge vectors of the affine problem.
    Working with edge vectors quotients out common translation. -/
theorem Balanced.minimum {a b c : Fit} {u v w : Vec}
    (ha : Joint a.p v w) (hb : Joint b.p w u) (hc : Joint c.p u v)
    (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1) :
    ∃ P Q R, Balanced a u P Q ∧ Balanced b v Q R ∧ Balanced c w R P ∧
      affineCost a b c u v w (Q-P) (R-Q) (P-R) = Fit.excess a b c ∧
      ∀ X Y Z, dot u X = height a.p.z → dot v Y = height b.p.z →
        dot w Z = height c.p.z → X+Y+Z=0 →
        Fit.excess a b c ≤ affineCost a b c u v w X Y Z ∧
        (affineCost a b c u v w X Y Z ≤ Fit.excess a b c →
          X = Q-P ∧ Y = R-Q ∧ Z = P-R) := by
  obtain ⟨P,p₀,p₁⟩ := two_lines w u hb.pos.ne' (c.D/2) (-a.U/2)
  obtain ⟨Q,q₀,q₁⟩ := two_lines u v hc.pos.ne' (a.D/2) (-b.U/2)
  obtain ⟨R,r₀,r₁⟩ := two_lines v w ha.pos.ne' (b.D/2) (-c.U/2)
  have a' : Balanced a u P Q := ⟨p₁,q₀⟩
  have b' : Balanced b v Q R := ⟨q₁,r₀⟩
  have c' : Balanced c w R P := ⟨r₁,p₀⟩
  refine ⟨P,Q,R,a',b',c',Balanced.value ha hb hc hu hv hw a' b' c',?_⟩
  intro X Y Z hX hY hZ h
  let A := X-(Q-P)
  let B := Y-(R-Q)
  let C := Z-(P-R)
  have hA : dot u A = 0 := by rw [show A=X-(Q-P) from rfl,dot_sub,hX,a'.height_eq]; exact sub_self _
  have hB : dot v B = 0 := by rw [show B=Y-(R-Q) from rfl,dot_sub,hY,b'.height_eq]; exact sub_self _
  have hC : dot w C = 0 := by rw [show C=Z-(P-R) from rfl,dot_sub,hZ,c'.height_eq]; exact sub_self _
  have cl : A+B+C=0 := by unfold A B C; rw [← h]; abel
  have eq : affineCost a b c u v w X Y Z = Fit.excess a b c + 8*cross A B := by
    have diff := Balanced.difference P Q R ha hb hc hu hv hw a' b' c' hA hB hC cl
    rw [show Q-P+A = X from add_sub_cancel _ _,show R-Q+B = Y from add_sub_cancel _ _,
      show P-R+C = Z from add_sub_cancel _ _] at diff
    exact diff
  have hpos := tangent_area hu hv ha.pos hb.pos hc.pos hA hB hC cl
  refine ⟨by linarith only [eq,hpos.1],?_⟩
  intro le
  have h₁ : A = 0 := hpos.2 (by linarith only [eq,le])
  have h₂ := congrArg (cross B) cl
  simp [h₁] at h₂
  have h₃ : B = 0 := (tangent_area hv hw hb.pos hc.pos ha.pos hB hC hA
    (cyclic A B C cl)).2 h₂.le
  have h₄ : C = 0 := by simpa [h₁,h₃] using cl
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₃,sub_eq_zero.mp h₄⟩

end
end Heptagon.ShortEdge
