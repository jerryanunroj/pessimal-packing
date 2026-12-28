module

public import Heptagon.Median

@[expose] public section

namespace Heptagon
noncomputable section
open Finset
open scoped Classical

@[ext] structure Flag where
  p : Pt
  q : Pt
  r : Pt
deriving DecidableEq

def Flag.rot (z : Flag) : Flag := ⟨z.q,z.r,z.p⟩

def flags (P : Finset Pt) (h : Heights) : Finset Flag :=
  ((P ×ˢ (P ×ˢ P)).image (fun v => Flag.mk v.1 v.2.1 v.2.2)).filter
    (fun z => Dart P h z.p z.q z.r)

variable {P : Finset Pt} {h : Heights} {n : ℕ} {ω : Pt → ℝ} {a : ℝ} {z : Flag}
theorem mem_flags : z ∈ flags P h ↔ Dart P h z.p z.q z.r := by
  constructor
  · exact fun hz => (mem_filter.mp hz).2
  · intro e
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(z.p,z.q,z.r),
      mem_product.mpr ⟨e.first,mem_product.mpr ⟨e.second,e.third⟩⟩,rfl⟩,e⟩

theorem Flag.rotate (hz : z ∈ flags P h) : z.rot ∈ flags P h :=
  mem_flags.mpr (mem_flags.mp hz).rot

theorem rotate_sum {M : Type} [AddCommMonoid M] (P : Finset Pt) (h : Heights)
    (f : Flag → M) : ∑ z ∈ flags P h, f z.rot = ∑ z ∈ flags P h, f z :=
  sum_bij' (fun z _ => z.rot) (fun z _ => z.rot.rot) (fun _ hz => Flag.rotate hz)
    (fun _ hz => Flag.rotate (Flag.rotate hz)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

def Middle (a : ℝ) (z : Flag) : Prop :=
  (proj a z.r < proj a z.p ∧ proj a z.p < proj a z.q) ∨
    (proj a z.q < proj a z.p ∧ proj a z.p < proj a z.r)

def middle (a : ℝ) (z : Flag) : ℕ := if Middle a z then 1 else 0

theorem one_middle (sep : Separates a P) (hz : z ∈ flags P h) :
    middle a z + middle a z.rot + middle a z.rot.rot = 1 := by
  have e := mem_flags.mp hz
  have pq := sep z.p e.first z.q e.second e.distinct
  have qr := sep z.q e.second z.r e.third e.rot.distinct
  have rp := sep z.r e.third z.p e.first e.rot.rot.distinct
  simp only [middle,Middle,Flag.rot]
  rcases lt_or_gt_of_ne pq with u|u <;> rcases lt_or_gt_of_ne qr with v|v <;>
    rcases lt_or_gt_of_ne rp with w|w <;>
      first | linarith | simp [u,v,w,u.not_gt,v.not_gt,w.not_gt]

theorem count_middle {P : Finset Pt} (sep : Separates a P) (h : Heights) :
    (flags P h).card = 3*((flags P h).filter (Middle a)).card := by
  have eq : ∑ z ∈ flags P h, (middle a z + middle a z.rot + middle a z.rot.rot) =
      ∑ _z ∈ flags P h, (1:ℕ) :=
    sum_congr rfl (fun _ hz => one_middle sep hz)
  rw [sum_add_distrib,sum_add_distrib,rotate_sum P h (middle a),
    rotate_sum P h (fun z => middle a z.rot),rotate_sum P h (middle a)] at eq
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  rw [card_filter]
  unfold middle at eq
  omega

theorem Framed.count_flags (F : Framed n ω P) (g : Generic P h)
    {S : Finset Pt} (sub : S ⊆ P) (inner : ∀ p ∈ S, InsideSquare n p) :
    6*S.card ≤ (flags P h).card := by
  obtain ⟨a,sep⟩ := projection P
  let maps := fun z : Flag => (z.p,decide (proj a z.p < proj a z.q))
  let med := (flags P h).filter (Middle a)
  have lo : (S ×ˢ (univ : Finset Bool)).card ≤ med.card := by
    apply card_le_card_of_surjOn maps
    rintro ⟨p,i⟩ hi
    have hp : p ∈ S := (mem_product.mp hi).1
    cases i
    · obtain ⟨q,r,e,left,right⟩ :=
        F.cross_both g (inner p hp) (sub hp) sep (by norm_num : (-1:ℝ) ≠ 0)
      have le : proj a q < proj a p := by linarith
      refine ⟨⟨p,q,r⟩,mem_filter.mpr ⟨mem_flags.mpr e,Or.inr ⟨le,?_⟩⟩,?_⟩
      · dsimp; linarith
      · simp [maps,le.not_gt]
    · obtain ⟨q,r,e,left,right⟩ :=
        F.cross_both g (inner p hp) (sub hp) sep (by norm_num : (1:ℝ) ≠ 0)
      have le : proj a p < proj a q := by linarith
      refine ⟨⟨p,q,r⟩,mem_filter.mpr ⟨mem_flags.mpr e,Or.inl ⟨?_,le⟩⟩,?_⟩
      · dsimp; linarith
      · simp [maps,le]
  simp only [card_product,card_univ,Fintype.card_bool] at lo
  unfold med at lo
  rw [count_middle sep h]
  omega

end
end Heptagon
