module

public import Universal.Strip

@[expose] public section

/- Two exterior open half-planes of distinct inscribed polygon edges cannot
meet inside a strictly convex body. -/
namespace Pessimal.Cap
noncomputable section
open Set

variable {K : Set ℂ} {a b c d x y : ℂ}

/-- Signed determinant, positive on the inner side of the oriented edge. -/
def side (a b x : ℂ) := det (b-a) (x-a)

@[simp] theorem side_start (a b : ℂ) : side a b a = 0 := by simp [side,det]

@[simp] theorem side_end (a b : ℂ) : side a b b = 0 := by unfold side det; ring

theorem side_neg (a b x : ℂ) : side a b x = -det (x-a) (b-a) := by unfold side det; ring

theorem side_mix (a b x y : ℂ) {s t : ℝ} (h : s+t = 1) :
    side a b (s • x + t • y) = s * side a b x + t * side a b y := by
  simp only [side,det,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,show s = 1-t by linarith]
  ring

/-- Both endpoints of the second edge are on the inner side of the first
edge, with at least one strictly inside. -/
structure Inner (a b c d : ℂ) : Prop where
  left : 0 ≤ side a b c
  right : 0 ≤ side a b d
  some : 0 < side a b c ∨ 0 < side a b d

theorem Inner.weighted (h : Inner a b c d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 < s * side a b c + t * side a b d := by
  rcases h.some with u | u
  · exact add_pos_of_pos_of_nonneg (mul_pos hs u) (mul_nonneg ht.le h.right)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le h.left) (mul_pos ht u)

theorem line_inside (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hc : Inner c d a b)
    (hy : 0 < side a b y) (hx : x ∈ K) (h0 : side a b x = 0) :
    0 ≤ side c d x := by
  have hn : det (b-a) (y-a) ≠ 0 := hy.ne'
  have he := frame_decompose hn a x
  rw [show det (b-a) (x-a) = 0 from h0,zero_div,zero_smul,add_zero] at he
  let t := det (x-a) (y-a) / det (b-a) (y-a)
  have hseg : Seg (frontier K) (b-a) a := ⟨ha,by simpa using hb⟩
  have hn' : b-a ≠ 0 := by
    intro e
    simp [e,det] at hn
  have hm : a + t • (b-a) ∈ K := he.symm ▸ hx
  have ht := hK.full_section hs hseg hn' hm
  have hx' : x = (1-t) • a + t • b := by
    calc
      x = a + t • (b-a) := he.symm
      _ = _ := by rw [sub_smul,one_smul,smul_sub]; abel
  rw [hx',side_mix _ _ _ _ (sub_add_cancel _ _)]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hc.left) (mul_nonneg ht.1 hc.right)

theorem separation (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hc : c ∈ K) (hd : d ∈ K)
    (h₁ : Inner a b c d) (h₂ : Inner c d a b)
    (hx : x ∈ K) (hout : side a b x ≤ 0) :
    0 ≤ side c d x := by
  have hw : ∃ y ∈ K, 0 < side a b y ∧ side c d y = 0 := by
    rcases h₁.some with h | h
    · exact ⟨c,hc,h,side_start c d⟩
    · exact ⟨d,hd,h,side_end c d⟩
  obtain ⟨y,hy,hin,hline⟩ := hw
  have hp : (0 : ℝ) ∈ segment ℝ (side a b x) (side a b y) := by
    rw [segment_eq_Icc (hout.trans hin.le)]
    exact ⟨hout,hin.le⟩
  obtain ⟨s,t,hs',ht,hst,he⟩ := hp
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs' ?_
    intro hz
    have ht' : t = 1 := by linarith
    exact hin.ne' (by simpa only [← hz,ht',zero_smul,zero_add,one_smul] using he)
  have hm := hK.convex hx hy hs' ht hst
  have h0 : side a b (s • x+t • y) = 0 := by
    rw [side_mix _ _ _ _ hst]
    exact he
  have hh := line_inside hK hs ha hb h₂ hin hm h0
  rw [side_mix _ _ _ _ hst, hline,mul_zero,add_zero] at hh
  exact nonneg_of_mul_nonneg_right hh hs0

end
end Pessimal.Cap
