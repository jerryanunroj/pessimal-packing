module

public import Comparison.Shear

@[expose] public section

/- Convex interpolation at the two aligned sections. A positive
outer gap gives a full section. If a gap is zero, the corresponding
outside point can be chosen on the given section itself. -/
namespace Pessimal.Comparison
noncomputable section
open Set Complex

variable {K : Set ℂ} {k : ℝ} {a b u v z : ℂ}

structure Tips (K : Set ℂ) (k : ℝ) (a b : ℂ) : Prop where
  top : a ∈ K
  bottom : b ∈ K
  above : 1 ≤ a.im
  below : b.im ≤ 0
  span : a.im - b.im = 2
  top_re : a.re ∈ Icc 0 k
  bottom_re : b.re ∈ Icc 0 k

namespace Stack

theorem bottom_full (h : Stack K k) (hu : u ∈ K) (hu' : u.im < 0)
    (hz : z ∈ K) (hz' : z.im = 0) : z.re ∈ Icc 0 k := by
  simpa using h.pair.extent h.pair.lower h.pair.upper (by simp) hu
    (by simpa using hu') hz hz'

theorem top_full (h : Stack K k) (hu : u ∈ K) (hu' : 1 < u.im)
    (hz : z ∈ K) (hz' : z.im = 1) : z.re ∈ Icc 0 k := by
  simpa using h.pair.extent h.pair.upper h.pair.lower (by simp) hu
    (by simp; linarith) hz hz'

private theorem within (h : Stack K k) (hr : Row K u k) (hu : u.re = 0) (hz : z ∈ K)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hrow : ∀ x ∈ K, x.im = (1-t)*u.im + t*z.im → x.re ∈ Icc 0 k) :
    z.re ∈ Icc 0 k := by
  have ht' := Ioc_subset_Icc_self ht
  have h1 := (hrow _ (atMix_mem h.pair.body hr.1 hz ht') (atMix_im _ _ _)).1
  have h2 := (hrow _ (atMix_mem h.pair.body hr.2 hz ht') (by simp)).2
  rw [atMix_re,hu,mul_zero,zero_add] at h1
  simp only [atMix_re,add_re,hu,ofReal_re,zero_add] at h2
  exact ⟨nonneg_of_mul_nonneg_right h1 ht.1,
    le_of_mul_le_mul_left (by linarith : t*z.re ≤ t*k) ht.1⟩

theorem below_strip (h : Stack K k) (hz : z ∈ K) (he : z.im < 0) : z.re ∈ Icc 0 k := by
  let t := 1/(1-z.im)
  have hp : 0 < 1-z.im := by linarith
  have ht : t ∈ Ioc (0:ℝ) 1 :=
    ⟨one_div_pos.mpr hp,(div_le_one hp).mpr (by linarith)⟩
  apply h.within h.pair.upper I_re hz ht
  intro x hx hx'
  apply h.bottom_full hz he hx
  rw [I_im] at hx'
  linarith only [hx',show t*(1-z.im) = 1 from div_mul_cancel₀ _ hp.ne']

theorem above_strip (h : Stack K k) (hz : z ∈ K) (he : 1 < z.im) : z.re ∈ Icc 0 k := by
  let t := 1/z.im
  have hp : 0 < z.im := by linarith
  have ht : t ∈ Ioc (0:ℝ) 1 :=
    ⟨one_div_pos.mpr hp,(div_le_one hp).mpr he.le⟩
  apply h.within h.pair.lower zero_re hz ht
  intro x hx hx'
  apply h.top_full hz he hx
  rw [hx',zero_im,mul_zero,zero_add,show t*z.im = 1 from div_mul_cancel₀ _ hp.ne']

theorem tips (h : Stack K k) : ∃ a b, Tips K k a b := by
  obtain ⟨a,ha,b,hb,he⟩ := h.tall
  have h1 : 1 ≤ a.im := by
    have h' := h.span _ h.pair.upper.1 _ hb
    rw [I_im] at h'
    linarith
  have h0 : b.im ≤ 0 := by
    have h' := h.span _ ha _ h.pair.lower.1
    rw [zero_im] at h'
    linarith
  have ht : ∃ u ∈ K, u.im = a.im ∧ u.re ∈ Icc 0 k := by
    rcases h1.eq_or_lt with hx | hx
    · exact ⟨I,h.pair.upper.1,hx,by simp [h.pair.pos.le]⟩
    · exact ⟨a,ha,rfl,h.above_strip ha hx⟩
  have hl : ∃ v ∈ K, v.im = b.im ∧ v.re ∈ Icc 0 k := by
    rcases h0.eq_or_lt with hx | hx
    · exact ⟨0,h.pair.lower.1,hx.symm,by simp [h.pair.pos.le]⟩
    · exact ⟨b,hb,rfl,h.below_strip hb hx⟩
  obtain ⟨u,hu,hu',hu''⟩ := ht
  obtain ⟨v,hv,hv',hv''⟩ := hl
  exact ⟨u,v,hu,hv,hu'.symm ▸ h1,hv'.symm ▸ h0,by rw [hu',hv',he],hu'',hv''⟩

private theorem interpolate (h : Stack K k) (hz : z ∈ K) (hu : u ∈ K)
    (hu' : u.re ∈ Icc 0 k) {p t l : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (he : p*z.im + t*u.im = (p+t)*l)
    (hb : 0 < p → ∀ x ∈ K, x.im = l → x.re ∈ Icc 0 k) :
    0 ≤ p*z.re + t*u.re ∧ 0 ≤ p*(k-z.re) + t*(k-u.re) := by
  rcases hp.eq_or_lt with hp | hp
  · rw [← hp,zero_mul,zero_mul,zero_add,zero_add]
    exact ⟨mul_nonneg ht hu'.1,mul_nonneg ht (sub_nonneg.mpr hu'.2)⟩
  have hf := add_pos_of_pos_of_nonneg hp ht
  have ht' : p/(p+t)+t/(p+t) = 1 := by rw [← add_div,div_self hf.ne']
  have hm := h.pair.body.convex hz hu (div_nonneg hp.le hf.le) (div_nonneg ht hf.le) ht'
  have hd := hb hp _ hm (by
    simp only [add_im,smul_im,smul_eq_mul,div_mul_eq_mul_div,← add_div]
    exact (div_eq_iff hf.ne').mpr (he.trans (mul_comm _ _)))
  simp only [Set.mem_Icc,add_re,smul_re,smul_eq_mul,div_mul_eq_mul_div,← add_div,
    le_div_iff₀ hf,div_le_iff₀ hf,zero_mul] at hd
  exact ⟨hd.1,by linarith⟩

theorem cone_top (h : Stack K k) (ht : Tips K k a b) (hz : z ∈ K) (he : z.im ≤ 1) :
    0 ≤ (a.im-1)*z.re + (1-z.im)*a.re ∧
    0 ≤ (a.im-1)*(k-z.re) + (1-z.im)*(k-a.re) :=
  h.interpolate hz ht.top ht.top_re (sub_nonneg.mpr ht.above) (sub_nonneg.mpr he)
    (l := 1) (by ring) (fun hp _ => h.top_full ht.top (sub_pos.mp hp))

theorem cone_bottom (h : Stack K k) (ht : Tips K k a b) (hz : z ∈ K) (he : 0 ≤ z.im) :
    0 ≤ (-b.im)*z.re + z.im*b.re ∧
    0 ≤ (-b.im)*(k-z.re) + z.im*(k-b.re) :=
  h.interpolate hz ht.bottom ht.bottom_re (neg_nonneg.mpr ht.below) he
    (l := 0) (by ring) (fun hp _ => h.bottom_full ht.bottom (neg_pos.mp hp))

end Stack
end
end Pessimal.Comparison
