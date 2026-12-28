module

public import Heptagon.Radius

@[expose] public section

namespace Heptagon
noncomputable section

variable {n : ℕ} {P : Finset Pt} {ω : Pt → ℝ} {h : Heights}
variable {p q r : Pt} {x y : ℝ}

theorem Framed.corner (F : Framed n ω P) (hx : x ∈ ends n) (hy : y ∈ ends n) :
    Pt.mk x y ∈ P := F.fence_in (fence_iff.mpr (Or.inl ⟨hx,ends_mesh hy⟩))

theorem lo_mem (n : ℕ) : -(n:ℝ) ∈ ends n := ends_iff.mpr (Or.inl rfl)
theorem hi_mem (n : ℕ) : (n:ℝ) ∈ ends n := ends_iff.mpr (Or.inr rfl)

def Wall (n : ℕ) (p q : Pt) : Prop :=
  (p.x < q.x ∧ p.y = -(n:ℝ) ∧ q.y = -(n:ℝ)) ∨
  (q.x < p.x ∧ p.y = n ∧ q.y = n) ∨
  (p.y < q.y ∧ p.x = n ∧ q.x = n) ∨
  (q.y < p.y ∧ p.x = -(n:ℝ) ∧ q.x = -(n:ℝ))

theorem Wall.outside (w : Wall n p q) : ¬ InsideSquare n p ∧ ¬ InsideSquare n q := by
  have bad {u : Pt} (h : InsideSquare n u) : -(n:ℝ) < u.x ∧ u.x < n ∧
      -(n:ℝ) < u.y ∧ u.y < n := ⟨(abs_lt.mp h.1).1,(abs_lt.mp h.1).2,abs_lt.mp h.2⟩
  constructor <;> intro h <;> obtain ⟨_,_,_,_⟩ := bad h <;>
    rcases w with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> linarith

theorem Framed.wall (F : Framed n ω P) (hp : p ∈ P) (hq : q ∈ P) (hn : p ≠ q)
    (left : ∀ z ∈ P, 0 ≤ turn p q z) : Wall n p q := by
  obtain ⟨px,py⟩ := F.box p hp
  obtain ⟨qx,qy⟩ := F.box q hq
  have endp : ∃ x ∈ ends n,
      0 ≤ (q.y-p.y)*(x-p.x) ∧ 0 ≤ (q.y-p.y)*(x-q.x) := by
    rcases le_total p.y q.y with u|u
    · exact ⟨(n:ℝ),hi_mem n,
        mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (abs_le.mp px).2),
        mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (abs_le.mp qx).2)⟩
    · exact ⟨-(n:ℝ),lo_mem n,
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u) (sub_nonpos.mpr (abs_le.mp px).1),
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u) (sub_nonpos.mpr (abs_le.mp qx).1)⟩
  obtain ⟨x,hx,ux,vx⟩ := endp
  rcases lt_trichotomy p.x q.x with a|a|a
  · have t := left _ (F.corner hx (lo_mem n))
    dsimp only [turn] at t
    have u : 0 ≤ -(n:ℝ)-p.y :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (q.x-p.x)*(-(n:ℝ)-p.y)) (sub_pos.mpr a)
    have v : 0 ≤ -(n:ℝ)-q.y :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (q.x-p.x)*(-(n:ℝ)-q.y)) (sub_pos.mpr a)
    exact Or.inl ⟨a,by linarith [(abs_le.mp py).1],by linarith [(abs_le.mp qy).1]⟩
  · have b : p.y ≠ q.y := fun e => hn (Pt.ext a e)
    rcases lt_or_gt_of_ne b with u|u
    · have t := left _ (F.corner (hi_mem n) (lo_mem n))
      dsimp only [turn] at t
      rw [a] at t
      have v : 0 ≤ q.x-(n:ℝ) :=
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (q.y-p.y)*(q.x-(n:ℝ))) (sub_pos.mpr u)
      exact Or.inr (Or.inr (Or.inl ⟨u,by linarith [(abs_le.mp qx).2],by linarith [(abs_le.mp qx).2]⟩))
    · have t := left _ (F.corner (lo_mem n) (lo_mem n))
      dsimp only [turn] at t
      rw [a] at t
      have v : 0 ≤ -(n:ℝ)-q.x :=
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (p.y-q.y)*(-(n:ℝ)-q.x)) (sub_pos.mpr u)
      exact Or.inr (Or.inr (Or.inr ⟨u,by linarith [(abs_le.mp qx).1],by linarith [(abs_le.mp qx).1]⟩))
  · have t := left _ (F.corner hx (hi_mem n))
    dsimp only [turn] at t
    have u : 0 ≤ p.y-(n:ℝ) :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (p.x-q.x)*(p.y-(n:ℝ))) (sub_pos.mpr a)
    have v : 0 ≤ q.y-(n:ℝ) :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (p.x-q.x)*(q.y-(n:ℝ))) (sub_pos.mpr a)
    exact Or.inr (Or.inl ⟨a,by linarith [(abs_le.mp py).2],by linarith [(abs_le.mp qy).2]⟩)

theorem Framed.right (F : Framed n ω P) (hp : p ∈ P) (hq : q ∈ P) (hn : p ≠ q)
    (hi : InsideSquare n p ∨ InsideSquare n q) : ∃ z ∈ P, 0 < turn q p z := by
  by_contra! he
  have w := F.wall hp hq hn (fun z hz => by linarith [he z hz,turn_rev p q z])
  exact hi.elim w.outside.1 w.outside.2

theorem Framed.star (F : Framed n ω P) (g : Generic P h)
    (hp : p ∈ P) (hi : InsideSquare n p) : ∃ q r, Dart P h p q r := by
  apply g.star F.pack hp
  · exact ⟨_,F.corner (hi_mem n) (hi_mem n),fun he => by
      have a := (abs_lt.mp hi.1).2
      rw [he] at a
      exact lt_irrefl _ a⟩
  · exact fun _ hq hn => F.right hq hp hn.symm (Or.inr hi)

theorem Dart.boundary (e : Dart P h p q r) (F : Framed n ω P)
    (none : ¬∃ s, Dart P h q p s) : Wall n p q := by
  apply F.wall e.first e.second e.distinct
  intro z hz
  by_contra! hbad
  exact none (e.reverse ⟨z,hz,by rw [turn_rev]; exact neg_pos.mpr hbad⟩)

end
end Heptagon
