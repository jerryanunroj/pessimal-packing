module

public import Universal.Sections

@[expose] public section

/- Counterclockwise orientation of the polygon obtained by joining
successive ends of rows in a strictly convex body. At either extremity
a row may consist of one vertex. -/
namespace Pessimal.Rows
noncomputable section
open Set Complex

variable {K : Set ℂ} {a b c l r : ℂ}

def Turn (a b c : ℂ) : Prop := 0 < det (b-a) (c-a)

theorem Turn.cycle (h : Turn a b c) : Turn b c a := by
  have he : det (c-b) (a-b) = det (b-a) (c-a) := by
    simp only [det,sub_re,sub_im]
    ring
  exact lt_of_lt_of_eq h he.symm

theorem above (h : Horiz K l r) (hc : r.im < c.im) : Turn l r c := by
  unfold Turn
  simp only [det,sub_re,sub_im,h.level,sub_self,zero_mul,sub_zero]
  exact mul_pos (sub_pos.mpr h.order) (sub_pos.mpr hc)

theorem below (h : Horiz K l r) (hc : c.im < r.im) : Turn r l c := by
  unfold Turn
  simp only [det,sub_re,sub_im,h.level,sub_self,zero_mul,sub_zero]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr h.order) (sub_neg.mpr hc)

/-- When a line through points of the body crosses a row strictly between
those points, the crossing is strictly between the two endpoints. -/
theorem through (h : Horiz K l r) (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : a ∈ K) (hb : b ∈ K) (ha' : a.im < r.im) (hb' : r.im < b.im) :
    Turn a r b ∧ Turn b l a := by
  have hab := ha'.trans hb'
  have hc : r.im ∈ openSegment ℝ a.im b.im := by
    rw [openSegment_eq_Ioo hab]
    exact ⟨ha',hb'⟩
  obtain ⟨u,v,hu,hv,h1,h2⟩ := hc
  let z := u • a + v • b
  have hz : z ∈ interior K :=
    hs ha hb (fun he => hab.ne (congrArg im he)) hu hv h1
  have hzy : z.im = r.im := by
    simpa only [z,add_im,smul_im] using h2
  obtain ⟨hleft,hright⟩ := h.interior_bounds hK hs hz (hzy.trans h.level.symm)
  have h0 : det (z-a) (b-a) = 0 := by
    simp only [z,det,sub_re,sub_im,add_re,add_im,smul_re,smul_im,smul_eq_mul,
      show u = 1-v by linarith]
    ring
  constructor
  · have he : det (r-a) (b-a) = (r.re-z.re) * (b.im-a.im) + det (z-a) (b-a) := by
      simp only [det,sub_re,sub_im,hzy]
      ring
    rw [Turn,he,h0,add_zero]
    exact mul_pos (sub_pos.mpr hright) (sub_pos.mpr hab)
  · have he : det (l-b) (a-b) = (z.re-l.re) * (b.im-a.im) - det (z-a) (b-a) := by
      simp only [det,sub_re,sub_im,hzy,h.level]
      ring
    rw [Turn,he,h0,sub_zero]
    exact mul_pos (sub_pos.mpr hleft) (sub_pos.mpr hab)

variable {n m : ℕ} {f : ℕ → ℂ} {alt : ℕ → ℕ}

/-- The right endpoint of row `i` is `f i`, the left endpoint is `f (alt i)`.
The row heights strictly increase. -/
structure Chain (K : Set ℂ) (n m : ℕ) (f : ℕ → ℂ) (alt : ℕ → ℕ) : Prop where
  body : Body K
  strict : StrictConvex ℝ K
  row : ∀ i ≤ m, Horiz K (f (alt i)) (f i) ∨ (alt i = i ∧ f i ∈ frontier K)
  paired : ∀ i, 0 < i → i < m → alt i ≠ i
  covers : ∀ j < n, ∃ i ≤ m, j = i ∨ j = alt i
  rises : ∀ i < m, (f i).im < (f (i+1)).im

namespace Chain

variable (h : Chain K n m f alt) {i j k : ℕ}

include h

theorem level (hi : i ≤ m) : (f (alt i)).im = (f i).im := by
  rcases h.row i hi with u | u
  · exact u.level
  · rw [u.1]

theorem right (hi : i ≤ m) : f i ∈ frontier K := by
  rcases h.row i hi with u | u
  · exact u.right
  · exact u.2

theorem left (hi : i ≤ m) : f (alt i) ∈ frontier K := by
  rcases h.row i hi with u | u
  · exact u.left
  · rw [u.1]
    exact u.2

theorem horizontal (hi : i ≤ m) (hne : alt i ≠ i) : Horiz K (f (alt i)) (f i) :=
  (h.row i hi).resolve_right (fun hp => hne hp.1)

theorem vertex (hj : j < n) : f j ∈ frontier K := by
  obtain ⟨i,hi,rfl|rfl⟩ := h.covers _ hj
  · exact h.right hi
  · exact h.left hi

theorem compare (hij : i < j) (hj : j ≤ m) : (f i).im < (f j).im := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact h.rises _ hj
    · exact (ih hlt (by omega)).trans (h.rises _ hj)


theorem same_level (hk : k ≤ m) (hjk : j = k ∨ j = alt k) :
    (f j).im = (f k).im := by
  rcases hjk with rfl | rfl
  · rfl
  · exact h.level hk

theorem oriented_side (hi : i < m) (hj : j < n) :
    (j ≠ i → j ≠ i+1 → Turn (f i) (f (i+1)) (f j)) ∧
    (j ≠ alt (i+1) → j ≠ alt i → Turn (f (alt (i+1))) (f (alt i)) (f j)) := by
  have hi' : i+1 ≤ m := hi
  have hgap := h.rises i hi
  have hgap' : (f (alt i)).im < (f (alt (i+1))).im := by
    rwa [h.level hi.le,h.level hi']
  have hmem := h.body.mem_of_frontier (h.vertex hj)
  obtain ⟨k,hk,hjk⟩ := h.covers j hj
  have hlev := h.same_level hk hjk
  by_cases h₁ : k < i
  · have hc := h.horizontal hi.le (h.paired i (by omega) hi)
    have hsmall : (f j).im < (f i).im := hlev.trans_lt (h.compare h₁ hi.le)
    constructor
    · intro _ _
      exact (through hc h.body h.strict hmem (h.body.mem_of_frontier (h.right hi'))
        hsmall hgap).1.cycle
    · intro _ _
      exact (through hc h.body h.strict hmem (h.body.mem_of_frontier (h.left hi'))
        hsmall (by rwa [h.level hi'])).2
  by_cases h₂ : i+1 < k
  · have hc := h.horizontal hi' (h.paired _ (by omega) (by omega))
    have hbig : (f (i+1)).im < (f j).im := lt_of_lt_of_eq (h.compare h₂ hk) hlev.symm
    constructor
    · intro _ _
      exact (through hc h.body h.strict (h.body.mem_of_frontier (h.right hi.le)) hmem
        hgap hbig).1
    · intro _ _
      exact (through hc h.body h.strict (h.body.mem_of_frontier (h.left hi.le)) hmem
        (by rwa [h.level hi.le]) hbig).2.cycle
  rcases (show k = i ∨ k = i+1 by omega) with rfl | rfl
  · constructor
    · intro hn _
      have he := hjk.resolve_left hn
      have hc := h.horizontal hk (fun hx => hn (he.trans hx))
      rw [he]
      exact (above hc hgap).cycle
    · intro _ hn
      have he := hjk.resolve_right hn
      have hc := h.horizontal hk (fun hx => hn (he.trans hx.symm))
      rw [he]
      exact (above hc (c := f (alt (k+1))) (by rwa [h.level hi'])).cycle.cycle
  · constructor
    · intro _ hn
      have he := hjk.resolve_left hn
      have hc := h.horizontal hk (fun hx => hn (he.trans hx))
      rw [he]
      exact (below hc hgap).cycle.cycle
    · intro hn _
      have he := hjk.resolve_right hn
      have hc := h.horizontal hk (fun hx => hn (he.trans hx.symm))
      rw [he]
      exact (below hc (c := f (alt i)) (by rwa [h.level hi.le])).cycle

theorem oriented_bottom (hne : alt 0 ≠ 0) (hj : j < n) (h₁ : j ≠ alt 0) (h₂ : j ≠ 0) :
    Turn (f (alt 0)) (f 0) (f j) := by
  obtain ⟨k,hk,hjk⟩ := h.covers j hj
  have hk' : 0 < k := by
    by_contra! hk'
    obtain rfl : k = 0 := by omega
    exact hjk.elim h₂ h₁
  apply above (h.horizontal (Nat.zero_le _) hne)
  rw [h.same_level hk hjk]
  exact h.compare hk' hk

theorem oriented_top (hne : alt m ≠ m) (hj : j < n) (h₁ : j ≠ m) (h₂ : j ≠ alt m) :
    Turn (f m) (f (alt m)) (f j) := by
  obtain ⟨k,hk,hjk⟩ := h.covers j hj
  have hk' : k < m := by
    by_contra! hk'
    obtain rfl : k = m := by omega
    exact hjk.elim h₁ h₂
  apply below (h.horizontal (le_refl _) hne)
  rw [h.same_level hk hjk]
  exact h.compare hk' (le_refl _)

end Chain
end
end Pessimal.Rows
