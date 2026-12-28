module

public import Comparison.Optimal

@[expose] public section

/- A unit-determinant shear with a translation puts the two interior
rows at levels zero and one, both with horizontal interval [0,k]. -/
namespace Pessimal.Comparison
noncomputable section
open Set Complex

variable {K : Set ℂ} {k d : ℝ} {p q : ℂ}

structure Stack (K : Set ℂ) (k : ℝ) : Prop where
  pair : Pair K 0 I k
  span : ∀ x ∈ K, ∀ y ∈ K, x.im - y.im ≤ 2
  tall : ∃ a ∈ K, ∃ b ∈ K, a.im - b.im = 2

theorem Pair.shear (h : Pair K p q k) (hK : Square K) (hb : ChordBound K d) :
    ∃ L, Stack L k ∧ ChordBound L d := by
  have hd : det 1 (q-p) = 1 := by simpa [det] using h.gap
  have hn : det 1 (q-p) ≠ 0 := hd.symm ▸ one_ne_zero
  let e := frame 1 (q-p) hn
  let L := e.symm '' ((fun z => -p + z) '' K)
  have hL : Body L := (h.body.shift_image (-p)).frame_image e.symm
  have mem (x : ℂ) : x ∈ L ↔ p + e x ∈ K := by
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      simpa only [ContinuousLinearEquiv.apply_symm_apply,add_neg_cancel_left] using hz
    · intro hx
      exact ⟨_,⟨_,hx,rfl⟩,by simp⟩
  have im (x : ℂ) : (p + e x).im = p.im + x.im := by
    simp [e,frame_apply,h.gap]
  have row (x : ℂ) (t : ℝ) : Row L x t ↔ Row K (p + e x) t := by
    have hh : e (t:ℂ) = (t:ℂ) := by
      apply Complex.ext <;> simp [e,frame_apply]
    simp only [Row,Seg,mem,map_add,hh,add_assoc]
  have span (x : ℂ) (hx : x ∈ L) (y : ℂ) (hy : y ∈ L) : x.im-y.im ≤ 2 := by
    have he := (hK.span ((mem x).mp hx) ((mem y).mp hy)).2
    rwa [im,im,add_sub_add_left_eq_sub] at he
  have tall : ∃ a ∈ L, ∃ b ∈ L, a.im - b.im = 2 := by
    obtain ⟨a,ha,b,hb',he⟩ := hK.tall
    let f (y : ℂ) := e.symm (-p+y)
    have hm {y : ℂ} (hy : y ∈ K) : f y ∈ L := ⟨_,⟨y,hy,rfl⟩,rfl⟩
    have him (x : ℂ) : x.im = p.im + (f x).im := by
      simpa only [f,ContinuousLinearEquiv.apply_symm_apply,add_neg_cancel_left] using im (f x)
    exact ⟨_,hm ha,_,hm hb',by linarith only [he,him a,him b]⟩
  refine ⟨L,⟨⟨hL,h.size,?_,?_,by simp,?_⟩,span,tall⟩,?_⟩
  · rw [row,map_zero,add_zero]
    exact h.lower
  · rw [row,show e I = q-p from frame_I hn,add_sub_cancel]
    exact h.upper
  · intro r s t hr hs he
    apply h.best ((row _ _).mp hr) ((row _ _).mp hs)
    rwa [im,im,add_sub_add_left_eq_sub]
  · have hf := (hb.translate (-p)).frame_symm_image hn
    rwa [hd,abs_one,div_one] at hf

end
end Pessimal.Comparison
