module

public import Universal.Cross
public import Universal.Rectangles

@[expose] public section

/- Simultaneous coordinates for the two inscribed rectangles. -/
namespace Pessimal
noncomputable section
open Set Complex

variable {K : Set ℂ} {D x y a b : ℝ} {z w p q : ℂ}

/-- The four boundary points of a rectangle given by its center and side lengths. -/
structure Corners (K : Set ℂ) (x y a b : ℝ) : Prop where
  ll : (⟨x-a/2,y-b/2⟩ : ℂ) ∈ frontier K
  lr : (⟨x+a/2,y-b/2⟩ : ℂ) ∈ frontier K
  ul : (⟨x-a/2,y+b/2⟩ : ℂ) ∈ frontier K
  ur : (⟨x+a/2,y+b/2⟩ : ℂ) ∈ frontier K

namespace Corners

theorem of_horizontal (hb : Seg (frontier K) 1 p) (ht : Seg (frontier K) 1 (p + D • I)) :
    Corners K (p.re+1/2) (p.im+D/2) 1 D := by
  constructor
  · convert hb.1 using 1
    apply Complex.ext <;> simp
  · convert hb.2 using 1
    apply Complex.ext <;> simp; ring
  · convert ht.1 using 1
    apply Complex.ext <;> simp; ring
  · convert ht.2 using 1
    apply Complex.ext <;> simp <;> ring

theorem of_vertical (hr : Seg (frontier K) I q) (hl : Seg (frontier K) I (q - D • (1:ℂ))) :
    Corners K (q.re-D/2) (q.im+1/2) D 1 := by
  constructor
  · convert hl.1 using 1
    apply Complex.ext <;> simp; ring
  · convert hr.1 using 1
    apply Complex.ext <;> simp
  · convert hl.2 using 1
    apply Complex.ext <;> simp <;> ring
  · convert hr.2 using 1
    apply Complex.ext <;> simp; ring

theorem translate (h : Corners K x y a b) (t : ℂ) :
    Corners ((fun p => t+p) '' K) (t.re+x) (t.im+y) a b := by
  constructor
  · rw [frontier_translate]
    exact ⟨_,h.ll,by apply Complex.ext <;> simp [add_sub_assoc]⟩
  · rw [frontier_translate]
    exact ⟨_,h.lr,by apply Complex.ext <;> simp [add_assoc,add_sub_assoc]⟩
  · rw [frontier_translate]
    exact ⟨_,h.ul,by apply Complex.ext <;> simp [add_assoc,add_sub_assoc]⟩
  · rw [frontier_translate]
    exact ⟨_,h.ur,by apply Complex.ext <;> simp [add_assoc]⟩

theorem reflect_x (h : Corners K x y a b) (hn : det (-1) I ≠ 0) :
    Corners (frame (-1) I hn '' K) (-x) y a b := by
  constructor <;> rw [frontier_frame]
  · exact ⟨_,h.lr,by apply Complex.ext <;> simp [frame_apply]; ring⟩
  · exact ⟨_,h.ll,by apply Complex.ext <;> simp [frame_apply]; ring⟩
  · exact ⟨_,h.ur,by apply Complex.ext <;> simp [frame_apply]; ring⟩
  · exact ⟨_,h.ul,by apply Complex.ext <;> simp [frame_apply]; ring⟩

theorem reflect_y (h : Corners K x y a b) (hn : det 1 (-I) ≠ 0) :
    Corners (frame 1 (-I) hn '' K) x (-y) a b := by
  constructor <;> rw [frontier_frame]
  · exact ⟨_,h.ul,by apply Complex.ext <;> simp [frame_apply]; ring⟩
  · exact ⟨_,h.ur,by apply Complex.ext <;> simp [frame_apply]; ring⟩
  · exact ⟨_,h.ll,by apply Complex.ext <;> simp [frame_apply]; ring⟩
  · exact ⟨_,h.lr,by apply Complex.ext <;> simp [frame_apply]; ring⟩

theorem interchange (h : Corners K x y a b) (hn : det (-I) (-1) ≠ 0) :
    Corners (frame (-I) (-1) hn '' K) (-y) (-x) b a := by
  constructor <;> rw [frontier_frame]
  · exact ⟨_,h.ur,by apply Complex.ext <;> simp [frame_apply] <;> ring⟩
  · exact ⟨_,h.lr,by apply Complex.ext <;> simp [frame_apply] <;> ring⟩
  · exact ⟨_,h.ul,by apply Complex.ext <;> simp [frame_apply] <;> ring⟩
  · exact ⟨_,h.ll,by apply Complex.ext <;> simp [frame_apply] <;> ring⟩

end Corners

/-- In normalized coordinates, the common chord bound is stronger than one.
Each coordinate direction admits a chord of length two. -/
structure Axes (R : ℝ) (K : Set ℂ) (D : ℝ) : Prop where
  body : Body K
  strict : StrictConvex ℝ K
  chord : ChordBound K D
  small : area K < R * D
  one_lt : 1 < D
  horiz : (1 : ℂ) ∈ sym K
  vert : I ∈ sym K

structure Layout (R : ℝ) (K : Set ℂ) (D x y : ℝ) : Prop extends Axes R K D where
  fst : Corners K 0 0 1 D
  snd : Corners K x y D 1


variable {R : ℝ}

namespace Axes

theorem translate (h : Axes R K D) (t : ℂ) : Axes R ((fun p => t+p) '' K) D where
  body := h.body.shift_image t
  strict := strictConvex_translate h.strict t
  chord := h.chord.translate t
  small := by rw [area_shift_image]; exact h.small
  one_lt := h.one_lt
  horiz := by rw [sym_translate]; exact h.horiz
  vert := by rw [sym_translate]; exact h.vert

theorem orthogonal (h : Axes R K D) (hn : det z w ≠ 0) (he : |det z w| = 1)
    (hz : (1:ℂ) ∈ frame z w hn '' sym K) (hw : I ∈ frame z w hn '' sym K) :
    Axes R (frame z w hn '' K) D where
  body := h.body.frame_image _
  strict := strictConvex_frame_image h.strict _
  chord := by simpa only [he,one_mul] using h.chord.frame_image hn
  small := by rw [area_frame,he,one_mul]; exact h.small
  one_lt := h.one_lt
  horiz := by rwa [sym_frame]
  vert := by rwa [sym_frame]

theorem center (h : Axes R K D) (h₁ : Corners K a b 1 D) (h₂ : Corners K x y D 1) :
    ∃ L, Layout R L D (-a+x) (-b+y) := by
  let t : ℂ := ⟨-a,-b⟩
  refine ⟨_,h.translate t,?_,h₂.translate t⟩
  simpa only [t, neg_add_cancel] using h₁.translate t

end Axes

namespace Layout

theorem reflect_x (h : Layout R K D x y) :
    ∃ L, Layout R L D (-x) y := by
  have hn : det (-1) I ≠ 0 := by simp [det]
  have hz : (1:ℂ) ∈ frame (-1) I hn '' sym K :=
    ⟨-1,sym_mem_neg h.horiz,by simp⟩
  have hw : I ∈ frame (-1) I hn '' sym K := ⟨_,h.vert,frame_I hn⟩
  refine ⟨_,h.toAxes.orthogonal hn (by simp [det]) hz hw,?_,h.snd.reflect_x hn⟩
  simpa using h.fst.reflect_x hn

theorem reflect_y (h : Layout R K D x y) :
    ∃ L, Layout R L D x (-y) := by
  have hn : det 1 (-I) ≠ 0 := by simp [det]
  have hz : (1:ℂ) ∈ frame 1 (-I) hn '' sym K := ⟨_,h.horiz,frame_one hn⟩
  have hw : I ∈ frame 1 (-I) hn '' sym K := ⟨-I,sym_mem_neg h.vert,by simp⟩
  refine ⟨_,h.toAxes.orthogonal hn (by simp [det]) hz hw,?_,h.snd.reflect_y hn⟩
  simpa using h.fst.reflect_y hn

theorem interchange (h : Layout R K D x y) :
    ∃ L, Layout R L D y x := by
  have hn : det (-I) (-1) ≠ 0 := by simp [det]
  have hz : (1:ℂ) ∈ frame (-I) (-1) hn '' sym K := ⟨-I,sym_mem_neg h.vert,by simp⟩
  have hw : I ∈ frame (-I) (-1) hn '' sym K := ⟨-1,sym_mem_neg h.horiz,by simp⟩
  have ha := h.toAxes.orthogonal hn (by simp [det]) hz hw
  simpa using ha.center (h.snd.interchange hn) (h.fst.interchange hn)

theorem normalize (h : Layout R K D x y) :
    ∃ L x' y', Layout R L D x' y' ∧ 0 ≤ y' ∧ y' ≤ x' := by
  have hx : ∃ L, Layout R L D |x| y := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact ⟨_,h⟩
    · rw [abs_of_nonpos hx]
      exact h.reflect_x
  obtain ⟨L,hL⟩ := hx
  have hy : ∃ M, Layout R M D |x| |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      exact ⟨_,hL⟩
    · rw [abs_of_nonpos hy]
      exact hL.reflect_y
  obtain ⟨M,hM⟩ := hy
  rcases le_total |y| |x| with hl | hl
  · exact ⟨_,_,_,hM,abs_nonneg _,hl⟩
  · obtain ⟨_,hh⟩ := hM.interchange
    exact ⟨_,_,_,hh,abs_nonneg _,hl⟩

end Layout

theorem frame_corners (hn : det z w ≠ 0)
    (hp : Seg (frontier K) z p) (hp' : Seg (frontier K) z (p + D • w))
    (hq : Seg (frontier K) w q) (hq' : Seg (frontier K) w (q - D • z)) :
    ∃ x y a b, Corners ((frame z w hn).symm '' K) x y 1 D ∧
      Corners ((frame z w hn).symm '' K) a b D 1 := by
  let e := (frame z w hn).symm
  have h₁ : Corners (e '' K) ((e p).re+1/2) ((e p).im+D/2) 1 D := by
    apply Corners.of_horizontal
    · simpa only [e,frame_symm_fst] using hp.frame_frontier e
    · simpa only [e,map_add,map_smul,frame_symm_fst,frame_symm_snd] using hp'.frame_frontier e
  have h₂ : Corners (e '' K) ((e q).re-D/2) ((e q).im+1/2) D 1 := by
    apply Corners.of_vertical
    · simpa only [e,frame_symm_snd] using hq.frame_frontier e
    · simpa only [e,map_sub,map_smul,frame_symm_fst,frame_symm_snd] using hq'.frame_frontier e
  exact ⟨_,_,_,_,h₁,h₂⟩

theorem Body.layout (hK : Body K) (hs : StrictConvex ℝ K)
    (hR : R ≤ 2) (h : area K < R * delta K) :
    ∃ L D x y, Layout R L D x y ∧ 0 ≤ y ∧ y ≤ x := by
  obtain ⟨z,hz,w,hw,hm,p,q,hp,hp',hq,hq'⟩ :=
    hK.two_rectangles hs hK.delta_pos hK.chordBound
  let e := (frame z w hm.ne').symm
  let D := delta K / det z w
  have hA : Axes R (e '' K) D := by
    refine ⟨hK.frame_image e,strictConvex_frame_image hs e,?_,?_,?_,?_,?_⟩
    · simpa only [abs_of_pos hm] using hK.chordBound.frame_symm_image hm.ne'
    · unfold D e
      rw [area_frame_symm,abs_of_pos hm,← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hm).mpr h
    · rw [one_lt_div hm]
      linarith only [hK.sym_det_le hz hw,h,mul_le_mul_of_nonneg_right hR hK.delta_pos.le]
    · rw [sym_frame]
      exact ⟨_,hz,frame_symm_fst hm.ne'⟩
    · rw [sym_frame]
      exact ⟨_,hw,frame_symm_snd hm.ne'⟩
  obtain ⟨_,_,_,_,h₁,h₂⟩ := frame_corners hm.ne' hp hp' hq hq'
  obtain ⟨M,hM⟩ := hA.center h₁ h₂
  obtain ⟨L,x,y,hL,hx,hy⟩ := hM.normalize
  exact ⟨L,D,x,y,hL,hx,hy⟩

end
end Pessimal
