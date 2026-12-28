module

public import Heptagon.Fence

@[expose] public section

namespace Heptagon
noncomputable section
open Finset

structure Framed (n : ℕ) (ω : Pt → ℝ) (P : Finset Pt) : Prop where
  box : ∀ p ∈ P, InSquare n p
  fence_in : fence n ⊆ P
  pack : Packed ω P
  cover : ∀ z, InSquare n z → ∃ p ∈ P, d2 z p ≤ 4

variable {n : ℕ} {R : ℝ} {P Q : Finset Pt} {ω : Pt → ℝ}

theorem Packed.join_far (hp : Packed ω P) (hq : Packed ω Q)
    (gap : ∀ p ∈ P, ∀ q ∈ Q, 4 ≤ d2 p q) : Packed ω (P ∪ Q) := by
  intro p ep q eq hn
  rcases mem_union.mp ep with a|a <;> rcases mem_union.mp eq with b|b
  · exact hp p a q b hn
  · exact distant ω (gap p a q b)
  · exact (distant ω (gap q b p a)).symm
  · exact hq p a q b hn

theorem Packed.add_far (hp : Packed ω P) {z : Pt}
    (gap : ∀ p ∈ P, 4 ≤ d2 z p) : Packed ω (insert z P) := by
  have ht : Packed ω {z} := by
    intro p ep q eq hn
    exact (hn ((mem_singleton.mp ep).trans (mem_singleton.mp eq).symm)).elim
  simpa only [singleton_union] using ht.join_far hp
    (fun a ha p ep => by rw [mem_singleton.mp ha]; exact gap p ep)

def bins (n : ℕ) : Finset (ℕ × ℕ) := range (2*n+1) ×ˢ range (2*n+1)

private theorem bin_mem {x : ℝ} (hx : |x| ≤ n) : ⌊x+n⌋₊ ∈ range (2*n+1) := by
  have h := abs_le.mp hx
  exact mem_range.mpr ((Nat.floor_lt (by linarith : 0 ≤ x+n)).mpr (by push_cast; linarith))

private theorem bin_gap {x y : ℝ} (hx : |x| ≤ n) (hy : |y| ≤ n)
    (e : ⌊x+n⌋₊ = ⌊y+n⌋₊) : (y-x)^2 ≤ 1 := by
  have a := Nat.floor_le (show 0 ≤ x+n by linarith [(abs_le.mp hx).1])
  have b := Nat.floor_le (show 0 ≤ y+n by linarith [(abs_le.mp hy).1])
  have c := Nat.lt_floor_add_one (x+n)
  have d := Nat.lt_floor_add_one (y+n)
  rw [e] at a c
  have e1 : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) e1 2

theorem Packed.crude (hp : Packed ω P) (hb : ∀ p ∈ P, InSquare n p) :
    P.card ≤ (bins n).card := by
  apply card_le_card_of_injOn (fun p => (⌊p.x+(n:ℝ)⌋₊,⌊p.y+(n:ℝ)⌋₊))
  · intro p ep
    exact mem_product.mpr ⟨bin_mem (hb p ep).1,bin_mem (hb p ep).2⟩
  · intro p ep q eq e
    by_contra hn
    have d := hp.spacing2 ep eq hn
    unfold d2 at d
    have a := bin_gap (hb p ep).1 (hb q eq).1 (congrArg Prod.fst e)
    have b := bin_gap (hb p ep).2 (hb q eq).2 (congrArg Prod.snd e)
    linarith

/-- Saturate the auxiliary square by cardinal maximality, keeping every
    original point and its mark. The added centers can have any marks. -/
theorem enlarge (hp : Packed ω P) (hb : ∀ p ∈ P, InSquare R p) (hr : R+2 ≤ n) :
    ∃ Q, P ⊆ Q ∧ Framed n ω Q := by
  classical
  let good := fun S : Finset Pt =>
    P ⊆ S ∧ (∀ p ∈ S, InSquare n p) ∧ fence n ⊆ S ∧ Packed ω S
  let S := P ∪ fence n
  have hs : good S := by
    refine ⟨subset_union_left,?_,subset_union_right,?_⟩
    · intro p ep
      rcases mem_union.mp ep with e|e
      · exact ⟨by linarith [(hb p e).1],by linarith [(hb p e).2]⟩
      · exact fence_box e
    · exact hp.join_far (fun _ h _ k m => distant ω (fence_gap h k m))
        (fun p h _ k => fence_far hr (hb p h) k)
  let feasible := fun k : ℕ => ∃ Q : Finset Pt, good Q ∧ Q.card = k
  have bound {Q} (h : good Q) : Q.card ≤ (bins n).card := h.2.2.2.crude h.2.1
  have initial : feasible S.card := ⟨S,hs,rfl⟩
  obtain ⟨Q,⟨inc,box,fs,pack⟩,eq⟩ := Nat.findGreatest_spec (bound hs) initial
  refine ⟨Q,inc,box,fs,pack,?_⟩
  intro z hz
  by_contra! hf
  have hn : z ∉ Q := by
    intro ez
    have h := hf z ez
    norm_num at h
  have next : good (insert z Q) := by
    refine ⟨inc.trans (subset_insert _ _),?_,fs.trans (subset_insert _ _),
      pack.add_far (fun q hq => (hf q hq).le)⟩
    intro p ep
    rcases mem_insert.mp ep with rfl|e
    · exact hz
    · exact box p e
  have ok : feasible (insert z Q).card := ⟨insert z Q,next,rfl⟩
  have large := Nat.le_findGreatest (bound next) ok
  rw [card_insert_of_notMem hn] at large
  omega

end
end Heptagon
