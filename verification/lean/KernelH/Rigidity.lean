module

public import KernelH.Motion
public import KernelH.Slide
public import KernelH.Marked

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real

private theorem uniqueness {P Q G H : Vec} (nz : 0 < cross G H)
    (e : dot G P = dot G Q) (f : dot H P = dot H Q) : P = Q := by
  apply Prod.ext <;> apply mul_left_cancel₀ nz.ne' <;> unfold dot at e f <;> unfold cross
  · linarith only [congrArg (fun z => H.2*z) e,congrArg (fun z => G.2*z) f]
  · linarith only [congrArg (fun z => H.1*z) e,congrArg (fun z => G.1*z) f]

private theorem left_two : cos (2*t)*(d-X)+sin (2*t)*Y = m := by
  have h := contact_right
  rw [show 5*t = π-2*t by linarith [t_seven],cos_pi_sub,sin_pi_sub] at h
  unfold m
  linarith only [h]

private theorem end_height {z : ℝ} (h : |z| = 1) : height z = m := by
  rw [height_eq,hfun,w,h]
  simp [m,u]
  ring

namespace Tri
variable {r : Tri} {a b c x y z : ℝ} {i j k : ℤ}

theorem Minimum.sharp (h : r.Minimum a b c) :
    critical ≤ r.score ∧
    ∃ (x y z : ℝ) (i j k : ℤ), r.Turn x i ∧ r.rot.Turn y j ∧ r.rot.rot.Turn z k ∧
      Model (r.f.pose x) (r.g.pose y) (r.h.pose z) r.f.N r.g.N r.h.N r.X r.Y r.Z := by
  obtain ⟨x,y,z,i,j,k,q₁,q₂,q₃,pat⟩ := h.turns
  have le := slide pat q₁.joint q₂.joint q₃.joint h.first.unit h.second.unit h.third.unit
    h.contact h.rot.contact h.rot.rot.contact h.closed
  exact ⟨le.1,x,y,z,i,j,k,q₁,q₂,q₃,le.2 h.low⟩

theorem Good.lower (h : r.Good a b c) : critical ≤ r.score := by
  rcases le_total critical r.score with done|low
  · exact done
  obtain ⟨s,hs,le⟩ := h.minimize low
  exact hs.sharp.1.trans le

theorem Good.minimum (h : r.Good a b c) (hl : r.score ≤ critical) : r.Minimum a b c :=
  ⟨h,hl,fun _ hs _ _ _ => hl.trans hs.lower⟩

private def along (f : Beam) := if f.g then Heptagon.X else d-Heptagon.X

private theorem shape (h : r.Minimum a b c)
    (q₁ : r.Turn x i) (q₂ : r.rot.Turn y j) (q₃ : r.rot.rot.Turn z k)
    (base : BaseSide (r.f.pose x) (r.g.pose y) (r.h.pose z) r.f.N r.X) :
    r.X = d • r.f.N ∧ -r.Z = along r.f • r.f.N + Heptagon.Y • perp r.f.N := by
  obtain ⟨ha,hb,hc,_,hy,hz,he⟩ := base
  simp only [Beam.pose] at ha hb hc hy hz
  have hd : dot r.f.N r.X = d := by
    rw [show dot r.f.N r.X = _ from h.contact,ha,height,d]; simp [add_comm]
  have hx : r.X = d • r.f.N := by
    have hx := resolve r.f.N r.X h.first.unit
    rwa [hd,he,zero_smul,add_zero] at hx
  refine ⟨hx,uniqueness q₁.joint.pos ?_ ?_⟩
  · have hY : dot r.g.N r.Y = m := h.rot.contact.trans (end_height hb)
    have hG : dot r.g.N r.f.N = -cos (t*z) := (dot_symm _ _).trans q₃.joint.cosine
    have hS : cross r.g.N r.f.N = -sin (t*z) := (cross_rev _ _).trans
      (congrArg Neg.neg q₃.joint.sine)
    have he := congrArg (dot r.g.N) h.closed
    rw [hx,dot_add,dot_add,dot_smul,hG,hY,dot_zero] at he
    rw [dot_neg,dot_add,dot_smul,dot_smul,hG,dot_perp,hS]
    cases e : r.f.g <;> simp [along,e] at hz ⊢ <;> rw [hz] at he ⊢
    · rw [mul_comm t 3] at he ⊢
      unfold m at he
      linarith only [he,contact_left]
    · rw [mul_comm t 2] at he ⊢
      linarith only [he,left_two]
  · have hZ : dot r.h.N r.Z = m := h.rot.rot.contact.trans (end_height hc)
    have hG : dot r.h.N r.f.N = -cos (t*y) := q₂.joint.cosine
    have hS : cross r.h.N r.f.N = sin (t*y) := q₂.joint.sine
    rw [dot_neg,hZ,dot_add,dot_smul,dot_smul,hG,dot_perp,hS]
    cases e : r.f.g <;> simp [along,e] at hy ⊢ <;> rw [hy]
    · rw [mul_comm t 2]
      linarith only [left_two]
    · rw [mul_comm t 3]
      unfold m
      linarith only [contact_left]

private theorem order (h : r.Good a b c) (eh : r.f.z = 0) (eg : |r.g.z| = 1)
    {n : ℝ} (hn : Same n (if r.f.g then b+π else a)) :
    let θ := if r.f.g then n else n+π
    Same a (θ+t) ∧ Same b (θ+t) ∧ Same c θ := by
  obtain ⟨k,hk⟩ := h.first.phase
  obtain ⟨l,hl⟩ := h.second.phase
  obtain ⟨j,hj⟩ := hn
  rw [eh,mul_zero] at hk
  let θ := if r.f.g then n else n+π
  have hb : Same b (θ+t) := by
    cases e : r.f.g <;> simp [e,θ] at hj ⊢
    · exact ⟨k-j-4,by push_cast; linarith [t_seven]⟩
    · exact ⟨-j-4,by push_cast; linarith [t_seven]⟩
  refine ⟨?_,hb,?_⟩
  · apply Same.trans _ hb
    exact ⟨-k,by push_cast; linarith⟩
  · obtain ⟨i,hi⟩ := hb
    change Same c θ
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp eg with e|e
    · rw [e] at hl
      exact ⟨i+l,by push_cast; linarith⟩
    · rw [e] at hl
      exact ⟨i+l+1,by push_cast; linarith⟩

variable {ω : Pt → ℝ} {P Q R : Pt}
private theorem mark_base (h : r.Minimum (ω P) (ω Q) (ω R))
    (q₁ : r.Turn x i) (q₂ : r.rot.Turn y j) (q₃ : r.rot.rot.Turn z k)
    (base : BaseSide (r.f.pose x) (r.g.pose y) (r.h.pose z) r.f.N r.X)
    (e₁ : r.X = vec P Q) (e₃ : r.Z = vec R P) :
    Marked ω P Q R ∨ Marked ω Q P R := by
  obtain ⟨n,hN,hn⟩ := h.first.normal
  have phase := order h.toGood base.1 base.2.1 hn
  obtain ⟨hx,hy⟩ := shape h q₁ q₂ q₃ base
  rw [e₁,hN] at hx
  rw [e₃,hN] at hy
  have h₁ := congrArg Prod.fst hx
  have h₂ := congrArg Prod.snd hx
  have h₃ := congrArg Prod.fst hy
  have h₄ := congrArg Prod.snd hy
  cases e : r.f.g <;> simp [e,along,vec,dir,perp] at phase h₁ h₂ h₃ h₄
  · refine Or.inr ⟨n+π,phase.2.1,phase.1,phase.2.2,?_,?_,Or.inr ⟨?_,?_⟩⟩ <;>
      simp only [cos_add_pi,sin_add_pi] <;> linarith
  · exact Or.inl ⟨n,phase.1,phase.2.1,phase.2.2,h₁,h₂,Or.inl
      ⟨by linarith only [h₃],by linarith only [h₄]⟩⟩

theorem Minimum.marked (h : r.Minimum (ω P) (ω Q) (ω R))
    (e₁ : r.X = vec P Q) (e₂ : r.Y = vec Q R) (e₃ : r.Z = vec R P) :
    Marked ω P Q R ∨ Marked ω Q P R ∨ Marked ω Q R P ∨
    Marked ω R Q P ∨ Marked ω R P Q ∨ Marked ω P R Q := by
  obtain ⟨x,y,z,i,j,k,q₁,q₂,q₃,base⟩ := h.sharp.2
  rcases base with ha|hb|hc
  · rcases mark_base h q₁ q₂ q₃ ha e₁ e₃ with f|f
    · exact Or.inl f
    · exact Or.inr (Or.inl f)
  · rcases mark_base h.rot q₂ q₃ q₁ hb e₂ e₁ with f|f
    · exact Or.inr (Or.inr (Or.inl f))
    · exact Or.inr (Or.inr (Or.inr (Or.inl f)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (mark_base h.rot.rot q₃ q₁ q₂ hc e₃ e₂))))

end Tri
end
end Heptagon.ShortEdge
