module

public import Heptagon.Lattice
public import Heptagon.Square

@[expose] public section

namespace Heptagon
noncomputable section
open Finset

def levels (a b c R : ℝ) : Finset ℝ :=
  (Icc ⌈(c-R-a)/b⌉ ⌊(c+R-a)/b⌋).image (fun j : ℤ => j*b+a)

def window (a b : ℝ) (C : Pt) (R : ℝ) : Finset Pt :=
  (levels a d C.x R ×ˢ levels b (2*Y) C.y R).image (fun z => Pt.mk z.1 z.2)

def latticeWindow (C : Pt) (R : ℝ) := window 0 0 C R ∪ window X Y C R

variable {x a b c R : ℝ} {p C : Pt}

theorem levels_iff (hb : 0 < b) :
    x ∈ levels a b c R ↔ (∃ j : ℤ, x = j*b+a) ∧ |x-c| ≤ R := by
  rw [levels,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have h := mem_Icc.mp hj
    have lo := (div_le_iff₀ hb).mp (Int.ceil_le.mp h.1)
    have hi := (le_div_iff₀ hb).mp (Int.le_floor.mp h.2)
    exact ⟨⟨j,rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨j,rfl⟩,e⟩
    obtain ⟨lo,hi⟩ := abs_le.mp e
    exact ⟨j,mem_Icc.mpr ⟨Int.ceil_le.mpr ((div_le_iff₀ hb).mpr (by linarith)),
      Int.le_floor.mpr ((le_div_iff₀ hb).mpr (by linarith))⟩,rfl⟩

theorem levels_count (a c R : ℝ) (hb : 0 < b) :
    2*R-b ≤ ((levels a b c R).card:ℝ)*b := by
  have inj : Function.Injective (fun j : ℤ => (j:ℝ)*b+a) := fun _ _ e =>
    Int.cast_inj.mp (mul_right_cancel₀ hb.ne' (add_right_cancel e))
  rw [levels,card_image_of_injective _ inj,Int.card_Icc]
  let s := (c+R-a)/b
  let t := (c-R-a)/b
  have e : (⌊s⌋:ℝ)+1-(⌈t⌉:ℝ) ≤ (((⌊s⌋+1-⌈t⌉).toNat):ℝ) := by
    have h : ⌊s⌋+1-⌈t⌉ ≤ ((⌊s⌋+1-⌈t⌉).toNat:ℤ) := by omega
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr h
  have bound : s-t-1 ≤ (((⌊s⌋+1-⌈t⌉).toNat):ℝ) := by
    linarith [Int.sub_one_lt_floor s,Int.ceil_lt_add_one t]
  have k := mul_le_mul_of_nonneg_right bound hb.le
  rw [sub_mul,sub_mul,show s*b = c+R-a from div_mul_cancel₀ _ hb.ne',
    show t*b = c-R-a from div_mul_cancel₀ _ hb.ne'] at k
  exact le_trans (by linarith : 2*R-b ≤ c+R-a-(c-R-a)-1*b) k

theorem window_iff :
    p ∈ window a b C R ↔ p ∈ coset a b ∧ InSquare R (shift C p) := by
  have hY : 0 < 2*Y := by linarith [Y_pos]
  constructor
  · intro ep
    obtain ⟨⟨x,y⟩,e,rfl⟩ := mem_image.mp ep
    obtain ⟨u,v⟩ := mem_product.mp e
    obtain ⟨i,r⟩ := (levels_iff d_pos).mp u
    obtain ⟨j,s⟩ := (levels_iff hY).mp v
    exact ⟨⟨i,j⟩,r,s⟩
  · rintro ⟨⟨u,v⟩,r,s⟩
    exact mem_image.mpr ⟨(p.x,p.y),mem_product.mpr
      ⟨(levels_iff d_pos).mpr ⟨u,r⟩,(levels_iff hY).mpr ⟨v,s⟩⟩,rfl⟩

theorem latticeWindow_iff :
    p ∈ latticeWindow C R ↔ p ∈ doubleLattice ∧ InSquare R (shift C p) := by
  rw [latticeWindow,mem_union,window_iff,window_iff,doubleLattice,Set.mem_union,or_and_right]

theorem window_count (a b : ℝ) (C : Pt) (hr : 2 ≤ R) :
    4*(R-2)^2 ≤ ((window a b C R).card:ℝ)*(d*(2*Y)) := by
  have inj : Function.Injective (fun z : ℝ × ℝ => Pt.mk z.1 z.2) :=
    fun _ _ e => Prod.ext (congrArg Pt.x e) (congrArg Pt.y e)
  rw [window,card_image_of_injective _ inj,card_product,Nat.cast_mul]
  have x : 2*(R-2) ≤ ((levels a d C.x R).card:ℝ)*d :=
    le_trans (by linarith [d_bounds.2]) (levels_count _ _ _ d_pos)
  have y : 2*(R-2) ≤ ((levels b (2*Y) C.y R).card:ℝ)*(2*Y) :=
    le_trans (by linarith [Y_bounds.2]) (levels_count _ _ _ (by linarith [Y_pos]))
  linarith [mul_le_mul x y (by linarith) (by linarith)]

theorem lattice_count (C : Pt) (hr : 2 ≤ R) :
    4*(R-2)^2 ≤ ((latticeWindow C R).card:ℝ)*(2*critical) := by
  have dis : Disjoint (window 0 0 C R) (window X Y C R) := by
    exact disjoint_left.mpr (fun _ h k => cosets_disjoint (window_iff.mp h).1 (window_iff.mp k).1)
  rw [latticeWindow,card_union_of_disjoint dis,Nat.cast_add,critical]
  linarith [window_count 0 0 C hr,window_count X Y C hr]

theorem lattice_packed (C : Pt) (R : ℝ) : Packed latticeMark (latticeWindow C R) :=
  fun _ hp _ hq ne => lattice_clear (latticeWindow_iff.mp hp).1 (latticeWindow_iff.mp hq).1 ne

theorem square_lower (C : Pt) (hr : 2 ≤ R) :
    4*(R-2)^2*density ≤ ((latticeWindow C R).card:ℝ)*(7*u*v) := by
  rw [← density_mul,mul_comm density,← mul_assoc _ _ density]
  exact mul_le_mul_of_nonneg_right (lattice_count C hr) density_pos.le

end
end Heptagon
