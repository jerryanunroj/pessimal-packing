module

public import Universal.Layout

@[expose] public section

/- Order and coverage of horizontal sections. -/
namespace Pessimal
noncomputable section
open Set Complex

variable {K : Set ℂ} {p q z l r : ℂ} {a b x y t v w : ℝ}

theorem horizontal_interior (hs : StrictConvex ℝ K)
    (hp : p ∈ K) (hq : q ∈ K) (hy : p.im = q.im)
    (hzy : z.im = p.im) (hl : p.re < z.re) (hr : z.re < q.re) :
    z ∈ interior K := by
  have hpq := hl.trans hr
  have hc : z.re ∈ openSegment ℝ p.re q.re := by
    rw [openSegment_eq_Ioo hpq]
    exact ⟨hl,hr⟩
  obtain ⟨u,v,hu,hv,h,he⟩ := hc
  have hne : p ≠ q := fun e => hpq.ne (congrArg re e)
  convert hs hp hq hne hu hv h using 1
  apply Complex.ext
  · simpa only [add_re,smul_re] using he.symm
  · simp only [hzy,hy,add_im,smul_im,smul_eq_mul,← add_mul,h,one_mul]

theorem vertical_interior (hs : StrictConvex ℝ K)
    (hp : p ∈ K) (hq : q ∈ K) (hx : p.re = q.re)
    (hzx : z.re = p.re) (hl : p.im < z.im) (hr : z.im < q.im) :
    z ∈ interior K := by
  have hpq := hl.trans hr
  have hc : z.im ∈ openSegment ℝ p.im q.im := by
    rw [openSegment_eq_Ioo hpq]
    exact ⟨hl,hr⟩
  obtain ⟨u,v,hu,hv,h,he⟩ := hc
  have hne : p ≠ q := fun e => hpq.ne (congrArg im e)
  convert hs hp hq hne hu hv h using 1
  apply Complex.ext
  · simp only [hzx,hx,add_re,smul_re,smul_eq_mul,← add_mul,h,one_mul]
  · simpa only [add_im,smul_im] using he.symm

/-- Two distinct boundary points on a horizontal line in left-to-right order. -/
structure Horiz (K : Set ℂ) (l r : ℂ) : Prop where
  left : l ∈ frontier K
  right : r ∈ frontier K
  level : l.im = r.im
  order : l.re < r.re

namespace Horiz

theorem bounds (h : Horiz K l r) (hK : Body K) (hs : StrictConvex ℝ K)
    (hz : z ∈ K) (hy : z.im = l.im) : l.re ≤ z.re ∧ z.re ≤ r.re := by
  constructor
  · by_contra! he
    exact h.left.2 (horizontal_interior hs hz (hK.mem_of_frontier h.right)
      (hy.trans h.level) hy.symm he h.order)
  · by_contra! he
    exact h.right.2 (horizontal_interior hs (hK.mem_of_frontier h.left) hz
      hy.symm h.level.symm h.order he)

theorem interior_bounds (h : Horiz K l r) (hK : Body K) (hs : StrictConvex ℝ K)
    (hz : z ∈ interior K) (hy : z.im = l.im) : l.re < z.re ∧ z.re < r.re := by
  have hb := h.bounds hK hs (interior_subset hz) hy
  refine ⟨lt_of_le_of_ne hb.1 ?_,lt_of_le_of_ne hb.2 ?_⟩
  · intro he
    exact h.left.2 ((Complex.ext he hy.symm).symm ▸ hz)
  · intro he
    exact h.right.2 ((Complex.ext he (hy.trans h.level)) ▸ hz)

/-- The shorter section cannot occur between a copy of itself and a longer section. -/
theorem outside (h : Horiz K l r) (hK : Body K) (hs : StrictConvex ℝ K)
    (hl : (⟨l.re,y⟩ : ℂ) ∈ K) (hr : (⟨r.re,y⟩ : ℂ) ∈ K) (hne : y ≠ l.im)
    (hp : p ∈ K) (hq : q ∈ K) (hy : p.im = q.im) (hw : r.re-l.re < q.re-p.re) :
    l.im ∉ segment ℝ y p.im := by
  rintro ⟨u,v,hu,hv,h1,he⟩
  have hv' : 0 < v := by
    refine lt_of_le_of_ne hv ?_
    intro h0
    have hu' : u = 1 := by linarith
    exact hne (by simpa only [hu',← h0,one_smul,zero_smul,add_zero] using he)
  have ha := hK.convex hl hp hu hv h1
  have hb := hK.convex hr hq hu hv h1
  have ha' := (h.bounds hK hs ha (by simpa only [add_im,smul_im] using he)).1
  have hb' := (h.bounds hK hs hb (by
    simp only [add_im,smul_im,← hy]
    exact he)).2
  simp only [add_re,smul_re,smul_eq_mul] at ha' hb'
  have hh := mul_lt_mul_of_pos_left hw hv'
  rw [show u = 1-v by linarith] at ha' hb'
  linarith

end Horiz


namespace Corners

theorem lower (h : Corners K x y a b) (ha : 0 < a) :
    Horiz K ⟨x-a/2,y-b/2⟩ ⟨x+a/2,y-b/2⟩ :=
  ⟨h.ll,h.lr,rfl,show x-a/2 < x+a/2 by linarith⟩

theorem upper (h : Corners K x y a b) (ha : 0 < a) :
    Horiz K ⟨x-a/2,y+b/2⟩ ⟨x+a/2,y+b/2⟩ :=
  ⟨h.ul,h.ur,rfl,show x-a/2 < x+a/2 by linarith⟩

theorem sandwich (h : Corners K x y a b) (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ K) (hq : q ∈ K) (hy : p.im = q.im) (hw : a < q.re-p.re) :
    y-b/2 < p.im ∧ p.im < y+b/2 := by
  have h₁ : y-b/2 < y+b/2 := by linarith
  have h₂ : x+a/2-(x-a/2) < q.re-p.re := by linarith
  constructor
  · by_contra! he
    apply (h.lower ha).outside hK hs (y := y+b/2)
      (hK.mem_of_frontier h.ul) (hK.mem_of_frontier h.ur) h₁.ne' hp hq hy h₂
    rw [segment_eq_uIcc]
    exact mem_uIcc.mpr (Or.inr ⟨he,h₁.le⟩)
  · by_contra! he
    apply (h.upper ha).outside hK hs (y := y-b/2)
      (hK.mem_of_frontier h.ll) (hK.mem_of_frontier h.lr) h₁.ne hp hq hy h₂
    rw [segment_eq_uIcc]
    exact mem_uIcc.mpr (Or.inl ⟨h₁.le,he⟩)

theorem longer (h : Corners K x y a b) (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Horiz K p q) (hw : a < q.re-p.re) :
    y-b/2 < p.im ∧ p.im < y+b/2 ∧ p.re < x-a/2 ∧ x+a/2 < q.re := by
  obtain ⟨h1,h2⟩ := h.sandwich hK hs ha hb
    (hK.mem_of_frontier hp.left) (hK.mem_of_frontier hp.right) hp.level hw
  have hl : (⟨x-a/2,p.im⟩ : ℂ) ∈ interior K :=
    vertical_interior hs (hK.mem_of_frontier h.ll) (hK.mem_of_frontier h.ul)
      rfl rfl h1 h2
  have hr : (⟨x+a/2,p.im⟩ : ℂ) ∈ interior K :=
    vertical_interior hs (hK.mem_of_frontier h.lr) (hK.mem_of_frontier h.ur)
      rfl rfl h1 h2
  exact ⟨h1,h2,(hp.interior_bounds hK hs hl rfl).1,(hp.interior_bounds hK hs hr rfl).2⟩

/-- A section of length two lies strictly between, and covers the projection
of, both shorter horizontal sides. -/
theorem horizontal_two (h : Corners K x y a b) (hK : Body K) (hs : StrictConvex ℝ K)
    (ha : 0 < a) (hb : 0 < b) (ha' : a < 2) (hu : (1:ℂ) ∈ sym K) :
    ∃ c h : ℝ, |c| < b/2 ∧ |h| < 1-a/2 ∧
      Horiz K ⟨x+h-1,y+c⟩ ⟨x+h+1,y+c⟩ := by
  obtain ⟨p,hp⟩ := hK.double_frontier_chord hu one_ne_zero
  have he : Horiz K p (p + 2 * 1) :=
    ⟨hp.1,hp.2,by simp,by simp⟩
  have hw : a < (p + 2 * 1).re-p.re := by simpa using ha'
  obtain ⟨h1,h2,h3,h4⟩ := h.longer hK hs ha hb he hw
  simp at h4
  refine ⟨p.im-y,p.re+1-x,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
  convert he using 1 <;> apply Complex.ext <;> simp; ring

end Corners


theorem Corners.unit_gap (h : Corners K a b 1 v) (hK : Body K) (hs : StrictConvex ℝ K)
    (h' : Corners K x y v 1) (hv : 1 < v) :
    |y-b| < (v-1)/2 := by
  have hw : 1 < x+v/2-(x-v/2) := by linarith
  have hv' : 0 < v := zero_lt_one.trans hv
  have h₁ : b-v/2 < y-1/2 := (h.sandwich hK hs zero_lt_one hv'
    (hK.mem_of_frontier h'.ll) (hK.mem_of_frontier h'.lr) rfl hw).1
  have h₂ : y+1/2 < b+v/2 := (h.sandwich hK hs zero_lt_one hv'
    (hK.mem_of_frontier h'.ul) (hK.mem_of_frontier h'.ur) rfl hw).2
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

variable {R : ℝ}

theorem Layout.gaps (h : Layout R K v x y) :
    |x| < (v-1)/2 ∧ |y| < (v-1)/2 := by
  have hn : det (-I) (-1) ≠ 0 := by simp [det]
  constructor
  · simpa using (h.snd.interchange hn).unit_gap (h.body.frame_image _)
      (strictConvex_frame_image h.strict _) (h.fst.interchange hn) h.one_lt
  · simpa using h.fst.unit_gap h.body h.strict h.snd h.one_lt

theorem Layout.extra_horizontal (h : Layout R K v x y) (hv : v < 2) :
    ∃ c g : ℝ, |c| < 1/2 ∧ |g| < 1-v/2 ∧
      Horiz K ⟨x+g-1,y+c⟩ ⟨x+g+1,y+c⟩ :=
  h.snd.horizontal_two h.body h.strict (zero_lt_one.trans h.one_lt) zero_lt_one hv h.horiz

theorem Layout.extra_vertical (h : Layout R K v x y) (hv : v < 2) :
    ∃ a b : ℝ, |a| < 1/2 ∧ |b| < 1-v/2 ∧
      (⟨-a,-1-b⟩ : ℂ) ∈ frontier K ∧ (⟨-a,1-b⟩ : ℂ) ∈ frontier K := by
  have hn : det (-I) (-1) ≠ 0 := by simp [det]
  let e := frame (-I) (-1) hn
  have hz : (1:ℂ) ∈ sym (e '' K) := by
    rw [sym_frame]
    exact ⟨-I,sym_mem_neg h.vert,by simp [e]⟩
  obtain ⟨a,b,ha,hb,hs⟩ := (h.fst.interchange hn).horizontal_two (h.body.frame_image e)
    (strictConvex_frame_image h.strict e) (zero_lt_one.trans h.one_lt) zero_lt_one hv hz
  have hm {u : ℂ} (hu : e u ∈ frontier (e '' K)) : u ∈ frontier K := by
    rw [frontier_frame] at hu
    obtain ⟨u₁,hu₁,he⟩ := hu
    exact e.injective he ▸ hu₁
  refine ⟨a,b,ha,hb,hm ?_,hm ?_⟩
  · convert hs.right using 1
    apply Complex.ext <;> simp [e,frame_apply]
  · convert hs.left using 1
    apply Complex.ext <;> simp [e,frame_apply]

end
end Pessimal
