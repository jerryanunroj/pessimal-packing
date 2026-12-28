module

public import Comparison.Maximum

@[expose] public section

/- The two intermediate rows are chosen by a compact maximization,
rather than an inverse function for strictly concave slice lengths.
This also allows sections of positive length on the extreme lines. -/
namespace Pessimal.Comparison
noncomputable section
open Set Complex

variable {K : Set ℂ} {x y k t : ℝ} {p q u v : ℂ}

def Row (K : Set ℂ) (p : ℂ) (x : ℝ) : Prop := Seg K (x:ℂ) p

def atMix (p q : ℂ) (t : ℝ) : ℂ := (1-t) • p + t • q

@[simp] theorem atMix_im (p q : ℂ) (t : ℝ) :
    (atMix p q t).im = (1-t)*p.im + t*q.im := by simp [atMix]

@[simp] theorem atMix_re (p q : ℂ) (t : ℝ) :
    (atMix p q t).re = (1-t)*p.re + t*q.re := by simp [atMix]

theorem atMix_mem (h : Body K) (hp : p ∈ K) (hq : q ∈ K) (ht : t ∈ Icc (0:ℝ) 1) :
    atMix p q t ∈ K :=
  h.convex hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

namespace Row

theorem point (hp : p ∈ K) : Row K p 0 := ⟨hp,by simpa using hp⟩

theorem join (hp : p ∈ K) (hq : q ∈ K) (he : q.im = p.im) :
    Row K p (q.re-p.re) := by
  have eq : p + ((q.re-p.re:ℝ):ℂ) = q := by
    apply Complex.ext <;> simp [he]
  exact ⟨hp,eq.symm ▸ hq⟩

theorem mix (hp : Row K p x) (hq : Row K q y) (h : Body K)
    (ht : t ∈ Icc (0:ℝ) 1) : Row K (atMix p q t) ((1-t)*x + t*y) := by
  refine ⟨atMix_mem h hp.1 hq.1 ht,?_⟩
  convert atMix_mem h hp.2 hq.2 ht using 1
  apply Complex.ext <;> simp [atMix]
  ring

theorem weaken (hp : Row K p x) (h : Body K) (hy : 0 ≤ y) (he : y ≤ x) :
    Row K p y := by
  rcases hy.eq_or_lt with hy | hy
  · rw [← hy]
    exact point hp.1
  have hx := hy.trans_le he
  have ht : y/x ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hy.le hx.le,(div_le_one hx).mpr he⟩
  have hm := (point hp.1).mix hp h ht
  rw [mul_zero,zero_add,div_mul_cancel₀ _ hx.ne',
    show atMix p p (y/x) = p by unfold atMix; rw [← add_smul,sub_add_cancel,one_smul]] at hm
  exact hm

theorem one : Row K p 1 ↔ Seg K 1 p := by simp [Row]

theorem two : Row K p 2 ↔ Seg K 2 p := by simp [Row]

end Row

structure Units (K : Set ℂ) (u v : ℂ) : Prop where
  lower : Row K u 1
  upper : Row K v 1
  span : ∀ {p}, Row K p 1 → p.im ∈ Icc u.im v.im

theorem Square.units (h : Square K) : ∃ u v, Units K u v ∧ v.im - u.im = F K 1 := by
  obtain ⟨v,u,hv,hu,hf⟩ := h.body.exists_F h.horiz
  simp only [det,one_re,one_im,one_mul,zero_mul,sub_zero,sub_im] at hf
  refine ⟨u,v,⟨Row.one.mpr hu,Row.one.mpr hv,?_⟩,hf⟩
  intro p hp
  have h1 := h.body.det_le_F hv (Row.one.mp hp)
  have h2 := h.body.det_le_F (Row.one.mp hp) hu
  simp only [det,one_re,one_im,one_mul,zero_mul,sub_zero,sub_im] at h1 h2
  constructor <;> linarith

/-- The lower and upper rows have the specified length and are one unit
apart. No such pair can have both lengths strictly larger. -/
structure Pair (K : Set ℂ) (p q : ℂ) (k : ℝ) : Prop where
  body : Body K
  size : 1 ≤ k
  lower : Row K p k
  upper : Row K q k
  gap : q.im-p.im = 1
  best : ∀ {r s : ℂ} {t : ℝ}, Row K r t → Row K s t → s.im-r.im = 1 → t ≤ k

namespace Square

private def candidates (K : Set ℂ) : Set (ℝ × ℂ × ℂ) :=
  (Icc (1:ℝ) 2 ×ˢ (K ×ˢ K)) ∩
    {a | a.2.1 + (a.1:ℂ) ∈ K ∧ a.2.2 + (a.1:ℂ) ∈ K ∧ a.2.2.im - a.2.1.im = 1}

private theorem candidates_compact (h : Square K) : IsCompact (candidates K) := by
  have hc := h.body.compact
  apply (isCompact_Icc.prod (hc.prod hc)).inter_right
  exact (hc.isClosed.preimage (by fun_prop)).inter
    ((hc.isClosed.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))

theorem pair (h : Square K) (hu : Units K u v) (hd : 1 ≤ v.im-u.im) :
    ∃ p q k, Pair K p q k := by
  let t := 1 / (v.im-u.im)
  have hp : 0 < v.im-u.im := by linarith
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,(div_le_one hp).mpr hd⟩
  have hm : Row K (atMix u v t) 1 := by
    simpa only [mul_one,sub_add_cancel] using hu.lower.mix hu.upper h.body ht
  have he : (atMix u v t).im-u.im = 1 := by
    rw [atMix_im]
    calc
      _ = t*(v.im-u.im) := by ring
      _ = 1 := div_mul_cancel₀ _ hp.ne'
  have hne : (candidates K).Nonempty :=
    ⟨(1,u,atMix u v t),⟨⟨le_rfl,by norm_num⟩,hu.lower.1,hm.1⟩,hu.lower.2,hm.2,he⟩
  obtain ⟨⟨k,p,q⟩,⟨⟨⟨hk,_⟩,ha,hb⟩,hc,hf,hg⟩,hmax⟩ :=
    h.candidates_compact.exists_isMaxOn hne continuous_fst.continuousOn
  refine ⟨p,q,k,h.body,hk,⟨ha,hc⟩,⟨hb,hf⟩,hg,?_⟩
  intro r s x hr hs hgap
  rcases le_total x 1 with h1 | h1
  · exact h1.trans hk
  have h2 : x ≤ 2 := by simpa using (h.span hr.2 hr.1).1
  exact hmax (show (x,r,s) ∈ candidates K from
    ⟨⟨⟨h1,h2⟩,hr.1,hs.1⟩,hr.2,hs.2,hgap⟩)

end Square
end
end Pessimal.Comparison
