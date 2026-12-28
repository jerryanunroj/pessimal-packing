module

public import Heptagon.Darts
public import Heptagon.Local

@[expose] public section

namespace Heptagon
noncomputable section

def Nearest (P : Finset Pt) (C p : Pt) : Prop :=
  ∀ z ∈ P, d2 C p ≤ d2 C z

structure EmptyDisk (P : Finset Pt) (C p q r : Pt) : Prop where
  first : Nearest P C p
  second : Nearest P C q
  third : Nearest P C r

variable {P : Finset Pt} {h : Heights} {C p q r s : Pt}

theorem Dart.disk (e : Dart P h p q r) (g : Generic P h) :
    ∃ C, EmptyDisk P C p q r := by
  obtain ⟨a,b,L,eq,er⟩ := (e.to_disk g).support
  let C : Pt := ⟨a/2,b/2⟩
  have identity (z : Pt) : slack pointSize p a b z = d2 C z - d2 C p := by
    rw [← slack_point]
    dsimp only [C]
    ring_nf
  rw [identity] at eq er
  have hp : Nearest P C p := by
    intro z hz
    have pos := L z hz
    rw [identity] at pos
    linarith
  exact ⟨C,hp,fun z hz => by linarith [hp z hz],fun z hz => by linarith [hp z hz]⟩

theorem Nearest.eq (h : Nearest P C p) (k : Nearest P C q)
    (hp : p ∈ P) (hq : q ∈ P) : d2 C p = d2 C q := le_antisymm (h q hq) (k p hp)

theorem circum_identity (eq : d2 C p = d2 C q) (er : d2 C p = d2 C r) :
    (len p q*len q r*len r p)^2 = 4*turn p q r^2*d2 C p := by
  have dot (s : Pt) (hs : d2 C p = d2 C s) : 2*inner p s C = d2 p s := by
    unfold d2 inner at *
    linarith
  have iden : 4*turn p q r^2*d2 C p =
      (2*inner p q C)^2*d2 p r+(2*inner p r C)^2*d2 p q -
      (2*inner p q C)*(2*inner p r C)*(2*inner p q r) := by
    unfold turn inner d2
    ring
  rw [mul_pow,mul_pow,len_sq,len_sq,len_sq,iden,dot q eq,dot r er,inner_sq,d2_symm r p]
  ring

theorem EmptyDisk.radius (d : EmptyDisk P C p q r) (e : Dart P h p q r)
    (hr : d2 C p ≤ 4) : len p q*len q r*len r p ≤ 4*turn p q r := by
  have eq := d.first.eq d.second e.first e.second
  have er := d.first.eq d.third e.first e.third
  apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (len_nonneg _ _) (len_nonneg _ _)) (len_nonneg _ _))
    (mul_nonneg (by norm_num) e.ccw.le)).mp
  rw [circum_identity eq er]
  linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (turn p q r))]

theorem disk_diameter (hp : d2 C p ≤ 4) (hq : d2 C q ≤ 4) :
    len p q ≤ 4 := by
  rw [d2_symm] at hp hq
  apply (sq_le_sq₀ (len_nonneg _ _) (by norm_num : (0:ℝ) ≤ 4)).mp
  rw [len_sq]
  linarith [d2_triangle p q C]

theorem EmptyDisk.score {ω : Pt → ℝ} (d : EmptyDisk P C p q r)
    (e : Dart P h p q r) (pack : Packed ω P) (hr : d2 C p ≤ 4) :
    critical ≤ turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q := by
  have hq := (d.second p e.first).trans hr
  have hs := (d.third p e.first).trans hr
  exact local_cartesian e.ccw (pack p e.first q e.second e.distinct)
    (pack q e.second r e.third e.rot.distinct) (pack r e.third p e.first e.rot.rot.distinct)
    (disk_diameter hr hq) (disk_diameter hq hs) (disk_diameter hs hr) (d.radius e hr)

theorem Dart.pair (e : Dart P h p q r) (f : Dart P h q p s)
    (g : Generic P h) (ω : Pt → ℝ) : credit ω p q r + credit ω q p s ≤ 0 := by
  unfold credit
  rw [len_symm q p,flow_reverse ω e.distinct]
  apply pair_sum (add_neg_cancel _)
  simp only [len_sq]
  rintro ⟨a,b⟩
  have iden : 2*excess pointSize p q r s =
      turn p q r*(d2 p s+d2 s q-d2 p q) + turn q p s*(d2 q r+d2 r p-d2 p q) := by
    unfold excess pointSize turn d2
    ring
  have w := (e.to_disk g).lower s f.third
  linarith [mul_neg_of_pos_of_neg e.ccw (show d2 p s+d2 s q-d2 p q < 0 by linarith),
    mul_neg_of_pos_of_neg f.ccw (show d2 q r+d2 r p-d2 p q < 0 by linarith)]

end
end Heptagon
