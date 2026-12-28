module

public import Heptagon.Packing
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace Heptagon
noncomputable section
open Finset

def InSquare (R : ℝ) (p : Pt) : Prop := |p.x| ≤ R ∧ |p.y| ≤ R
def InsideSquare (R : ℝ) (p : Pt) : Prop := |p.x| < R ∧ |p.y| < R

def mesh (n : ℕ) : Finset ℝ := (range (n+1)).image (fun j : ℕ => 2*(j:ℝ)-n)
def ends (n : ℕ) : Finset ℝ := {-(n:ℝ),(n:ℝ)}
def fence (n : ℕ) : Finset Pt :=
  (((ends n) ×ˢ (mesh n)) ∪ ((mesh n) ×ˢ (ends n))).image (fun v => Pt.mk v.1 v.2)

variable {n : ℕ} {x y : ℝ} {p q : Pt}

theorem ends_iff : x ∈ ends n ↔ x = -(n:ℝ) ∨ x = n := by simp [ends]

theorem ends_mesh (h : x ∈ ends n) : x ∈ mesh n := by
  rw [mesh,mem_image]
  rcases ends_iff.mp h with rfl|rfl
  · exact ⟨0,by simp,by simp⟩
  · exact ⟨n,by simp,by ring⟩

theorem mesh_bound (h : x ∈ mesh n) : |x| ≤ n := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have le : (j:ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith⟩

theorem mesh_gap (hx : x ∈ mesh n) (hy : y ∈ mesh n) (lt : x < y) : 2 ≤ y-x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ij : i < j := Nat.cast_lt (α:=ℝ) |>.mp (by linarith : (i:ℝ) < j)
  have h : ((i+1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr ij
  push_cast at h
  linarith

theorem mesh_gap_sq (hx : x ∈ mesh n) (hy : y ∈ mesh n) (hne : x ≠ y) : 4 ≤ (y-x)^2 := by
  rcases lt_or_gt_of_ne hne with h|h
  · nlinarith [mesh_gap hx hy h]
  · nlinarith [mesh_gap hy hx h]

theorem mesh_near (h : |x| ≤ n) : ∃ z ∈ mesh n, |x-z| ≤ 1 := by
  have ex := abs_le.mp h
  let a := (x+n+1)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : a < ((n+1 : ℕ):ℝ) := by unfold a; push_cast; linarith
  refine ⟨2*(⌊a⌋₊:ℝ)-n,mem_image.mpr ⟨⌊a⌋₊,mem_range.mpr ((Nat.floor_lt ha).mpr hb),rfl⟩,?_⟩
  have lo := Nat.floor_le ha
  have hi := Nat.lt_floor_add_one a
  unfold a at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mesh_approx (h : |x| ≤ n) (y : ℝ) :
    ∃ z ∈ mesh n, (z-y)^2 ≤ (x-y)^2+1 := by
  have ex := abs_le.mp h
  rcases le_total (-(n:ℝ)) y with hlo|hlo
  · rcases le_total y (n:ℝ) with hhi|hhi
    · obtain ⟨z,hz,hb⟩ := mesh_near (abs_le.mpr ⟨hlo,hhi⟩)
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hs
      exact ⟨z,hz,by linarith [sq_nonneg (x-y)]⟩
    · exact ⟨n,ends_mesh (ends_iff.mpr (Or.inr rfl)),
        by nlinarith [mul_nonneg (sub_nonneg.mpr ex.2) (sub_nonneg.mpr hhi)]⟩
  · exact ⟨-(n:ℝ),ends_mesh (ends_iff.mpr (Or.inl rfl)),
      by nlinarith [mul_nonneg (sub_nonneg.mpr ex.1) (sub_nonneg.mpr hlo)]⟩

theorem fence_iff : p ∈ fence n ↔
    (p.x ∈ ends n ∧ p.y ∈ mesh n) ∨ (p.x ∈ mesh n ∧ p.y ∈ ends n) := by
  constructor
  · intro hp
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hp
    simpa only [mem_union,mem_product] using h
  · intro hp
    exact mem_image.mpr ⟨(p.x,p.y),by simpa only [mem_union,mem_product] using hp,rfl⟩

theorem fence_mesh (hp : p ∈ fence n) : p.x ∈ mesh n ∧ p.y ∈ mesh n := by
  rcases fence_iff.mp hp with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨ends_mesh x,y⟩
  · exact ⟨x,ends_mesh y⟩

theorem fence_box (hp : p ∈ fence n) : InSquare n p :=
  ⟨mesh_bound (fence_mesh hp).1,mesh_bound (fence_mesh hp).2⟩

theorem fence_card (n : ℕ) : (fence n).card ≤ 4*(n+1) := by
  have hm : (mesh n).card ≤ n+1 := card_image_le.trans (card_range _).le
  have he : (ends n).card ≤ 2 := by
    simpa [ends] using card_insert_le (-(n:ℝ)) ({(n:ℝ)} : Finset ℝ)
  unfold fence
  apply card_image_le.trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul he hm) (Nat.mul_le_mul hm he)).trans (by omega)

theorem fence_gap (hp : p ∈ fence n) (hq : q ∈ fence n) (ne : p ≠ q) : 4 ≤ d2 p q := by
  obtain ⟨x,y⟩ := fence_mesh hp
  obtain ⟨a,b⟩ := fence_mesh hq
  unfold d2
  by_cases hx : p.x = q.x
  · linarith [mesh_gap_sq y b (fun hy => ne (Pt.ext hx hy)),sq_nonneg (q.x-p.x)]
  · linarith [mesh_gap_sq x a hx,sq_nonneg (q.y-p.y)]

theorem ends_far (h : |x|+2 ≤ n) (e : y ∈ ends n) : 4 ≤ (y-x)^2 := by
  have hh := abs_le.mp (show |x| ≤ n-2 by linarith)
  rcases ends_iff.mp e with rfl|rfl
  · nlinarith [show x+n ≥ 2 by linarith]
  · nlinarith [show (n:ℝ)-x ≥ 2 by linarith]

theorem fence_far {R : ℝ} (h : R+2 ≤ n) (hp : InSquare R p) (hq : q ∈ fence n) : 4 ≤ d2 p q := by
  unfold d2
  rcases fence_iff.mp hq with ⟨x,_⟩|⟨_,y⟩
  · linarith [ends_far (by linarith [hp.1] : |p.x|+2 ≤ n) x,sq_nonneg (q.y-p.y)]
  · linarith [ends_far (by linarith [hp.2] : |p.y|+2 ≤ n) y,sq_nonneg (q.x-p.x)]

end
end Heptagon
