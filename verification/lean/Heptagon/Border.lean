module

public import Heptagon.Walls

@[expose] public section

namespace Heptagon
noncomputable section
variable {n : ℕ} {P : Finset Pt} {ω : Pt → ℝ} {h : Heights}
variable {p q r s : Pt}

/-- The first oriented side steps along the square by exactly two. -/
def Border (n : ℕ) (p q : Pt) : Prop :=
  (q.x-p.x = 2 ∧ p.y = -(n:ℝ) ∧ q.y = -(n:ℝ)) ∨
  (p.x-q.x = 2 ∧ p.y = n ∧ q.y = n) ∨
  (q.y-p.y = 2 ∧ p.x = n ∧ q.x = n) ∨
  (p.y-q.y = 2 ∧ p.x = -(n:ℝ) ∧ q.x = -(n:ℝ))

theorem Dart.border (e : Dart P h p q r) (F : Framed n ω P) (g : Generic P h)
    (none : ¬∃ s, Dart P h q p s) : Border n p q := by
  obtain ⟨C,D⟩ := e.disk g
  have hC := D.center e F
  rcases e.boundary F none with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · have k := F.next_x D.first D.second e.first e.second hC
      (ends_iff.mpr (Or.inl b)) (c.trans b.symm) a
    exact Or.inl ⟨k,b,c⟩
  · have k := F.next_x D.second D.first e.second e.first hC
      (ends_iff.mpr (Or.inr c)) (b.trans c.symm) a
    exact Or.inr (Or.inl ⟨k,b,c⟩)
  · have k := F.next_y D.first D.second e.first e.second hC
      (ends_iff.mpr (Or.inr b)) (c.trans b.symm) a
    exact Or.inr (Or.inr (Or.inl ⟨k,b,c⟩))
  · have k := F.next_y D.second D.first e.second e.first hC
      (ends_iff.mpr (Or.inl c)) (b.trans c.symm) a
    exact Or.inr (Or.inr (Or.inr ⟨k,b,c⟩))

theorem Border.det_eq (a : Border n p q) : det p q = 2*(n:ℝ) := by
  unfold det
  rcases a with ⟨e,x,y⟩|⟨e,x,y⟩|⟨e,x,y⟩|⟨e,x,y⟩ <;> rw [x,y] <;>
    linarith [congrArg (fun v : ℝ => (n:ℝ)*v) e]

theorem Border.mem (a : Border n p q) (F : Framed n ω P) (hp : p ∈ P) :
    p ∈ fence n := by
  rw [fence_iff]
  rcases a with ⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩
  · have v := ends_iff.mpr (Or.inl e)
    exact Or.inr ⟨F.on_y hp v,v⟩
  · have v := ends_iff.mpr (Or.inr e)
    exact Or.inr ⟨F.on_y hp v,v⟩
  · have v := ends_iff.mpr (Or.inr e)
    exact Or.inl ⟨v,F.on_x hp v⟩
  · have v := ends_iff.mpr (Or.inl e)
    exact Or.inl ⟨v,F.on_x hp v⟩

set_option maxHeartbeats 1100000 in
theorem Border.unique (a : Border n p q) (b : Border n p s)
    (hq : InSquare n q) (hs : InSquare n s) : q = s := by
  obtain ⟨qx,qX⟩ := abs_le.mp hq.1
  obtain ⟨qy,qY⟩ := abs_le.mp hq.2
  obtain ⟨sx,sX⟩ := abs_le.mp hs.1
  obtain ⟨sy,sY⟩ := abs_le.mp hs.2
  rcases a with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases b with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
      apply Pt.ext <;> linarith

end
end Heptagon
