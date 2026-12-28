module

public import KernelH.Triangles

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section

def Pose.flip (a : Pose) : Pose := ⟨!a.g,a.z,a.x⟩
theorem Pose.twice (a : Pose) : a.flip.flip = a := by simp [flip]

namespace Fit
def flip (a : Fit) : Fit := ⟨a.p.flip,a.ρ,a.b⟩
private theorem D_flip (a : Fit) : a.flip.D = a.U := by
  simp [D,U,k,act,flip,Pose.flip,sg_not]
private theorem U_flip (a : Fit) : a.flip.U = a.D := by
  simp [D,U,k,act,flip,Pose.flip,sg_not,sub_eq_add_neg]
private theorem f_flip (a : Fit) : a.flip.f = a.f := rfl

private theorem corner_flip (a b c : Fit) : corner a.flip c.flip b.flip = corner a b c := by
  rw [corner,corner,D_flip,U_flip,show a.flip.p.x = a.p.x from rfl]
  ring

theorem excess_flip (a b c : Fit) : excess a.flip c.flip b.flip = excess a b c := by
  simp only [excess,corner_flip,f_flip]
  ring

private theorem base_flip {a b c : Fit} (h : base a b c) : base a.flip c.flip b.flip := by
  obtain ⟨ha,hb,hc,hx,hy,hz,ea,eb,ec⟩ := h
  refine ⟨ha,hc,hb,hx,?_,?_,ea,ec,eb⟩
  · simp [flip,Pose.flip,hz]; grind
  · simp [flip,Pose.flip,hy]; grind

theorem model_flip {a b c : Fit} (h : model a b c) : model a.flip c.flip b.flip := by
  rcases h with h|h|h
  · exact Or.inl (base_flip h)
  · exact Or.inr (Or.inr (base_flip h))
  · exact Or.inr (Or.inl (base_flip h))

theorem model_rot {a b c : Fit} (h : model a b c) : model b c a := by
  rcases h with h|h|h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Fit

theorem Cert.flip {a b c : Pose} (h : Cert a b c) : Cert a.flip c.flip b.flip := by
  obtain ⟨r,s,t,hr,hs,ht,h⟩ := h
  refine ⟨r,t,s,hr,ht,hs,?_⟩
  intro i k j
  have e := Fit.excess_flip ⟨a,r,i⟩ ⟨b,s,j⟩ ⟨c,t,k⟩
  exact ⟨(h i j k).1.trans e.ge,fun l => Fit.model_flip ((h i j k).2 (e.ge.trans l))⟩

theorem Cert.rot {a b c : Pose} (h : Cert a b c) : Cert b c a := by
  obtain ⟨r,s,t,hr,hs,ht,h⟩ := h
  refine ⟨s,t,r,hs,ht,hr,?_⟩
  intro j k i
  have e := Fit.excess_rot ⟨a,r,i⟩ ⟨b,s,j⟩ ⟨c,t,k⟩
  exact ⟨(h i j k).1.trans e.ge,fun l => Fit.model_rot ((h i j k).2 (e.ge.trans l))⟩

/-- The integer part of one angle, with the phase correction and
    the open bounds obtained from the adjacent edges. -/
structure Label (a b c : Pose) (i : ℤ) : Prop where
  phase : |a.z| ≤ 1
  pos : 0 < a.x
  form : a.x = i + (if b.g then 0 else b.z) + (if c.g then c.z else 0)
  parity : i % 2 = (if b.g = c.g then 1 else 0)
  lower : 1 < (i:ℝ)+(b.z+c.z)/2
  upper : (i:ℝ)+(b.z+c.z)/2 < 4

theorem Label.flip {a b c : Pose} {i : ℤ} (h : Label a b c i) :
    Label a.flip c.flip b.flip i := by
  refine ⟨h.phase,h.pos,?_,?_,?_,?_⟩
  · simp only [Pose.flip]
    have hh := h.form
    rcases Bool.eq_false_or_eq_true b.g with l|l <;> rcases Bool.eq_false_or_eq_true c.g with r|r <;>
      simp [l,r] at hh ⊢ <;> linarith
  · simpa [Pose.flip,eq_comm] using h.parity
  · simpa [Pose.flip,add_comm c.z b.z] using h.lower
  · simpa [Pose.flip,add_comm c.z b.z] using h.upper

structure Pattern (a b c : Pose) (i j k : ℤ) : Prop where
  h₀ : Label a b c i
  h₁ : Label b c a j
  h₂ : Label c a b k
  sum : a.x+b.x+c.x = 7
  even : ∃ m : ℤ, a.z+b.z+c.z = 2*(m:ℝ)

namespace Pattern
variable {a b c : Pose} {i j k : ℤ}

theorem rot (h : Pattern a b c i j k) : Pattern b c a j k i := by
  obtain ⟨n,hn⟩ := h.even
  exact ⟨h.h₁,h.h₂,h.h₀,by linarith [h.sum],n,by linarith⟩

theorem flip (h : Pattern a b c i j k) : Pattern a.flip c.flip b.flip i k j := by
  obtain ⟨n,hn⟩ := h.even
  exact ⟨h.h₀.flip,h.h₂.flip,h.h₁.flip,by simp only [Pose.flip]; linarith [h.sum],
    n,by simp only [Pose.flip]; linarith⟩

private theorem index {u v : ℝ} {l : ℤ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hl : 1 < (l:ℝ)+(u+v)/2) (hr : (l:ℝ)+(u+v)/2 < 4) :
    1 ≤ l ∧ l ≤ 4 := by
  rw [abs_le] at hu hv
  have h₁ : 0 < (l:ℝ) := by linarith
  have h₂ : (l:ℝ) < 5 := by linarith
  have h₃ : 0 < l := by exact_mod_cast h₁
  have h₄ : l < 5 := by exact_mod_cast h₂
  omega

theorem limits (h : Pattern a b c i j k) :
    1 ≤ i ∧ i ≤ 4 ∧ 1 ≤ j ∧ j ≤ 4 ∧ 1 ≤ k ∧ k ≤ 4 := by
  have i' := index h.h₁.phase h.h₂.phase h.h₀.lower h.h₀.upper
  have j' := index h.h₂.phase h.h₀.phase h.h₁.lower h.h₁.upper
  have k' := index h.h₀.phase h.h₁.phase h.h₂.lower h.h₂.upper
  omega

theorem sum_phases (h : Pattern a b c i j k) :
    a.z+b.z+c.z = 7-i-j-k ∧ (i+j+k = 5 ∨ i+j+k = 7 ∨ i+j+k = 9) := by
  have h₀ := h.h₀.form
  have h₁ := h.h₁.form
  have h₂ := h.h₂.form
  have eq : a.z+b.z+c.z = 7-i-j-k := by
    cases e : a.g <;> cases f : b.g <;> cases g : c.g <;>
      simp [e,f,g] at h₀ h₁ h₂ <;> linarith [h.sum]
  obtain ⟨m,hm⟩ := h.even
  have h' : (2:ℝ)*m = 7-i-j-k := by linarith
  have h'' : 2*m = 7-i-j-k := by exact_mod_cast h'
  have h₁ : (-2:ℝ) < m := by linarith [abs_le.mp h.h₀.phase,abs_le.mp h.h₁.phase,abs_le.mp h.h₂.phase]
  have h₂ : (m:ℝ) < 2 := by linarith [abs_le.mp h.h₀.phase,abs_le.mp h.h₁.phase,abs_le.mp h.h₂.phase]
  have h₃ : -2 < m := by exact_mod_cast h₁
  have h₄ : m < 2 := by exact_mod_cast h₂
  exact ⟨eq,by omega⟩

private theorem same {u v w x y z : ℝ}
    (h : Pattern ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨false,w,z⟩ i j k) :
    Cert ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨false,w,z⟩ := by
  obtain ⟨hz,dis⟩ := h.sum_phases
  have lim := h.limits
  have pa := h.h₀.parity
  have pb := h.h₁.parity
  have pc := h.h₂.parity
  simp only [ite_true] at pa pb pc
  have cases' : (i=3 ∧ j=3 ∧ k=3) ∨
      (i=1 ∧ j=3 ∧ k=3) ∨ (i=3 ∧ j=1 ∧ k=3) ∨ (i=3 ∧ j=3 ∧ k=1) ∨
      (i=1 ∧ j=1 ∧ k=3) ∨ (i=1 ∧ j=3 ∧ k=1) ∨ (i=3 ∧ j=1 ∧ k=1) := by omega
  have fa := h.h₀.form
  have fb := h.h₁.form
  have fc := h.h₂.form
  simp at fa fb fc
  subst x y z
  have ha := h.h₀.phase
  have hb := h.h₁.phase
  have hc := h.h₂.phase
  have pos := And.intro h.h₀.pos (And.intro h.h₁.pos h.h₂.pos)
  have low := And.intro h.h₀.lower (And.intro h.h₁.lower h.h₂.lower)
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals norm_num at hz low pos ha hb hc ⊢
  · exact Table.case333 u v w ha hb hc (by linarith) pos.1 pos.2.1 pos.2.2
  · exact Table.case133 u v w ha hb hc (by linarith) (by linarith) pos.1 pos.2.1 pos.2.2
  · exact (Table.case133 v w u hb hc ha (by linarith) (by linarith) pos.2.1 pos.2.2 pos.1).rot.rot
  · exact (Table.case133 w u v hc ha hb (by linarith) (by linarith) pos.2.2 pos.1 pos.2.1).rot
  · exact Table.case113 u v w ha hb hc (by linarith) pos.1 pos.2.1 pos.2.2
  · exact (Table.case113 w u v hc ha hb (by linarith) pos.2.2 pos.1 pos.2.1).rot
  · exact (Table.case113 v w u hb hc ha (by linarith) pos.2.1 pos.2.2 pos.1).rot.rot

private theorem mixed {u v w x y z : ℝ}
    (h : Pattern ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨true,w,z⟩ i j k) :
    Cert ⟨false,u,x⟩ ⟨false,v,y⟩ ⟨true,w,z⟩ := by
  obtain ⟨hz,dis⟩ := h.sum_phases
  have lim := h.limits
  have pa := h.h₀.parity
  have pb := h.h₁.parity
  have pc := h.h₂.parity
  simp at pa pb pc
  have bad : ¬(i=4 ∧ j=4 ∧ k=1) := by
    rintro ⟨rfl,rfl,rfl⟩
    have hl := h.h₂.lower
    have hc := h.h₂.phase
    norm_num at hl hc hz
    linarith [abs_le.mp hc]
  have cases' : (i=2 ∧ j=4 ∧ k=3) ∨ (i=4 ∧ j=2 ∧ k=3) ∨
      (i=2 ∧ j=2 ∧ k=3) ∨ (i=2 ∧ j=4 ∧ k=1) ∨ (i=4 ∧ j=2 ∧ k=1) ∨
      (i=2 ∧ j=2 ∧ k=1) := by omega
  have fa := h.h₀.form
  have fb := h.h₁.form
  have fc := h.h₂.form
  simp at fa fb fc
  subst x y z
  have ha := h.h₀.phase
  have hb := h.h₁.phase
  have hc := h.h₂.phase
  have pos := And.intro h.h₀.pos h.h₂.pos
  have low := And.intro h.h₀.upper (And.intro h.h₁.upper h.h₂.lower)
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals norm_num at hz low pos ha hb hc ⊢
  · exact Table.case243 u v w ha hb hc (by linarith) pos.1 (by norm_num) pos.2
  · exact Table.case423 u v w ha hb hc (by linarith) pos.1 (by norm_num) pos.2
  · exact Table.case223 u v w ha hb hc (by linarith) pos.1 (by norm_num) pos.2
  · exact Table.case241 u v w ha hb hc (by linarith) (by linarith) (by linarith)
      pos.1 (by norm_num) pos.2
  · exact Table.case421 u v w ha hb hc (by linarith) (by linarith) (by linarith)
      pos.1 (by norm_num) pos.2
  · exact Table.case221 u v w ha hb hc (by linarith) pos.1 (by norm_num) pos.2

private theorem unflip (h : Cert a.flip c.flip b.flip) : Cert a b c := by
  simpa only [Pose.twice] using h.flip

/-- Every order of the three signs reduces by cyclic relabeling and
    reflection to one of the two columns of the pattern table. -/
theorem certify (h : Pattern a b c i j k) : Cert a b c := by
  obtain ⟨x,u,p⟩ := a
  obtain ⟨y,v,q⟩ := b
  obtain ⟨z,w,r⟩ := c
  cases x <;> cases y <;> cases z
  · exact same h
  · exact mixed h
  · exact (mixed h.rot.rot).rot
  · apply unflip
    exact (mixed h.flip.rot).rot.rot
  · exact (mixed h.rot).rot.rot
  · apply unflip
    exact mixed h.flip
  · apply unflip
    exact (mixed h.flip.rot.rot).rot
  · exact unflip (same h.flip)

end Pattern
end
end Heptagon.ShortEdge
