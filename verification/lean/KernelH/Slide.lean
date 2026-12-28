module

public import KernelH.Balance
public import KernelH.Patterns

@[expose] public section
namespace Heptagon.ShortEdge
noncomputable section
open Real

/-- Recognition of the base of the model. The final equality says that
    the base edge has no tangential displacement. -/
def BaseSide (a b c : Pose) (u X : Vec) :=
  a.z = 0 ∧ |b.z| = 1 ∧ |c.z| = 1 ∧ a.x = 2 ∧
  b.x = (if a.g then 3 else 2) ∧ c.x = (if a.g then 2 else 3) ∧ cross u X = 0

def Model (a b c : Pose) (u v w X Y Z : Vec) :=
  BaseSide a b c u X ∨ BaseSide b c a v Y ∨ BaseSide c a b w Z

private theorem model_tangents {x y : ℝ}
    (hx : 2*sin (2*t)*x = cos (2*t)*(d-2*C)-m)
    (hy : 2*sin (3*t)*y = cos (3*t)*(d+2*C)-m) : x = y := by
  have hs : 0 < sin (2*t) := by rw [sin_two_mul]; exact mul_pos (mul_pos (by norm_num) v_pos) u_pos
  have hr : 0 < sin (3*t) := by linarith [sin3_bounds]
  have id : (cos (2*t)*(d-2*C)-m) * sin (3*t) = (cos (3*t)*(d+2*C)-m) * sin (2*t) := by
    have hc : cos (3*t) = 2*u^2-u-1/2 := by
      rw [cos_three_mul,show cos t = u from rfl]
      linarith [u_cubic]
    rw [hc,C_eq,cos_two_mul,sin_two_mul,sin_3t,show cos t = u from rfl,show sin t = v from rfl]
    unfold d m
    linarith only [congrArg (fun z => (8*u^3+5*u^2-13*u/2-5/2)*v*z) u_cubic]
  rw [← hx,← hy] at id
  exact mul_left_cancel₀ (mul_pos hs hr).ne' (by linarith only [id])

private theorem model_base {a b c : Fit} {u v w P Q R : Vec}
    (hb : Joint b.p w u) (hc : Joint c.p u v)
    (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (a' : Balanced a u P Q) (b' : Balanced b v Q R) (c' : Balanced c w R P)
    (h : Fit.base a b c) : BaseSide a.p b.p c.p u (Q-P) := by
  obtain ⟨ha,hb',hc',hx,hy,hz,ea,eb,ec⟩ := h
  refine ⟨ha,hb',hc',hx,hy,hz,?_⟩
  have h₀ : height a.p.z = d := by rw [ha,height,d]; simp [add_comm]
  have h₁ : height b.p.z = m := by rw [height_eq,hfun,ShortEdge.w,hb']; simp [m,Heptagon.u]; ring
  have h₂ : height c.p.z = m := by rw [height_eq,hfun,ShortEdge.w,hc']; simp [m,Heptagon.u]; ring
  have p := (Balanced.coordinates hc hu hv a' b').1
  have q := (Balanced.coordinates hb hw hu c' a').2
  simp only [hy,hz,Fit.D,Fit.U,h₀,h₁,h₂,Fit.k,ea,eb,ec,mul_zero,sub_zero,add_zero,mul_one] at p q
  rw [cross_sub,sub_eq_zero]
  by_cases e : a.p.g = true
  · simp [sg,e,show t*2 = 2*t by ring,show t*3 = 3*t by ring,sub_eq_add_neg] at p q
    exact model_tangents (by linarith only [p]) (by linarith only [q])
  · simp [sg,e,show t*2 = 2*t by ring,show t*3 = 3*t by ring] at p q
    exact (model_tangents (by linarith only [q]) (by linarith only [p])).symm

def objective (a b c : Pose) (u v w X Y Z : Vec) :=
  cross X Y/2 + short a.g a.z (cross u X) + short b.g b.z (cross v Y) + short c.g c.z (cross w Z)

theorem slide {a b c : Pose} {u v w X Y Z : Vec} {i j k : ℤ}
    (pat : Pattern a b c i j k)
    (ha : Joint a v w) (hb : Joint b w u) (hc : Joint c u v)
    (hu : dot u u = 1) (hv : dot v v = 1) (hw : dot w w = 1)
    (hX : dot u X = height a.z) (hY : dot v Y = height b.z) (hZ : dot w Z = height c.z)
    (h : X+Y+Z=0) :
    critical ≤ objective a b c u v w X Y Z ∧
      (objective a b c u v w X Y Z ≤ critical → Model a b c u v w X Y Z) := by
  obtain ⟨r,s,t,hr,hs,ht,cert⟩ := pat.certify
  obtain ⟨i,ea⟩ := Fit.lower a r hr.1 hr.2 (cross u X)
  obtain ⟨j,eb⟩ := Fit.lower b s hs.1 hs.2 (cross v Y)
  obtain ⟨k,ec⟩ := Fit.lower c t ht.1 ht.2 (cross w Z)
  let d : Fit := ⟨a,r,i⟩
  let e : Fit := ⟨b,s,j⟩
  let f : Fit := ⟨c,t,k⟩
  obtain ⟨P,Q,R,a',b',c',_,best⟩ :=
    Balanced.minimum (a:=d) (b:=e) (c:=f) ha hb hc hu hv hw
  have op := best X Y Z hX hY hZ h
  have h0 : 0 ≤ Fit.excess d e f := (cert i j k).1
  have cost : affineCost d e f u v w X Y Z ≤ 16*(objective a b c u v w X Y Z-critical) := by
    unfold affineCost objective d e f
    linarith only [ea,eb,ec]
  constructor
  · linarith only [cost,h0,op.1]
  intro le
  have eq : Fit.model d e f := (cert i j k).2 (by
    change Fit.excess d e f ≤ 0
    linarith only [cost,le,op.1])
  obtain ⟨xu,yv,zw⟩ := op.2 (by linarith only [cost,le,h0])
  rw [xu,yv,zw]
  rcases eq with e'|e'|e'
  · exact Or.inl (model_base hb hc hu hv hw a' b' c' e')
  · exact Or.inr (Or.inl (model_base hc ha hv hw hu b' c' a' e'))
  · exact Or.inr (Or.inr (model_base ha hb hw hu hv c' a' b' e'))

end
end Heptagon.ShortEdge
