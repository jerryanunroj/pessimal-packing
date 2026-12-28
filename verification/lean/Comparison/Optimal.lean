module

public import Comparison.Rows

@[expose] public section

/- Wherever a maximizing row has a point of the body beyond it, the
row is a full horizontal section. Every longer row lies in the closed
slab between the two lines. -/
namespace Pessimal.Comparison.Pair
noncomputable section
open Set Filter Topology Complex

variable {K : Set ℂ} {k x y : ℝ} {p q r s u v z : ℂ}

theorem pos (h : Pair K p q k) : 0 < k := zero_lt_one.trans_le h.size

theorem unable (h : Pair K p q k) (hr : Row K r x) (hs : Row K s y)
    (hg : |s.im-r.im| = 1) (hx : k < x) (hy : k < y) : False := by
  let a := min x y
  have ha : k < a := lt_min hx hy
  have ha' := (h.pos.trans ha).le
  have h1 := hr.weaken h.body ha' (min_le_left x y)
  have h2 := hs.weaken h.body ha' (min_le_right x y)
  apply ha.not_ge
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hg with he | he
  · exact h.best h1 h2 he
  · exact h.best h2 h1 (by linarith)

private theorem gap_eq {a b : ℝ} (hg : |a| = 1) : a*b*a = b := by
  have hf : a^2 = 1 := by rw [← sq_abs,hg,one_pow]
  rw [mul_right_comm,← sq, hf,one_mul]

/-- A row that can be moved outwards is already of maximal allowed
length. If it had slack, move it out a little and interpolate the
opposite row towards it by the same displacement. -/
theorem full (h : Pair K p q k) (hr : Row K r x) (hs : Row K s k)
    (hg : |s.im-r.im| = 1) (hz : z ∈ K) (he : 0 < (s.im-r.im)*(r.im-z.im)) : x ≤ k := by
  by_contra! hx
  let d := (s.im-r.im)*(r.im-z.im)
  have hd : 0 < d := he
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t*d < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (isOpen_lt (by fun_prop : Continuous (fun t : ℝ => t*d)) continuous_const).eventually_mem
      (by simp)
  have hw : ∀ᶠ t : ℝ in 𝓝[>] 0, k < (1-t)*x := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun t : ℝ => (1-t)*x))).eventually_mem
      (by simpa using hx)
  obtain ⟨t,ht1,ht2,hx',ht0⟩ := (ht.and (hu.and (hw.and eventually_mem_nhdsWithin))).exists
  have ht' : 0 < t := ht0
  have htd := mul_pos ht' hd
  have ha := hr.mix (Row.point hz) h.body ⟨ht'.le,ht1.le⟩
  have hb := hs.mix hr h.body ⟨htd.le,ht2.le⟩
  apply h.unable ha hb
  · rw [atMix_im,atMix_im]
    have hdt : t*d*(s.im-r.im) = t*(r.im-z.im) := by
      rw [mul_assoc,gap_eq hg]
    rw [show (1-t*d)*s.im + t*d*r.im - ((1-t)*r.im + t*z.im) = s.im-r.im by linarith]
    exact hg
  · simpa using hx'
  · linarith only [mul_pos htd (sub_pos.mpr hx)]

theorem extent (h : Pair K p q k) (hr : Row K r k) (hs : Row K s k)
    (hg : |s.im-r.im| = 1) (hz : z ∈ K) (he : 0 < (s.im-r.im)*(r.im-z.im))
    (hu : u ∈ K) (hd : u.im = r.im) : u.re ∈ Icc r.re (r.re+k) := by
  have h1 := Row.join hu hr.2 (by simp [hd])
  have h2 := Row.join hr.1 hu hd
  have h3 := h.full h1 hs (by rwa [hd]) hz (by rwa [hd])
  have h4 := h.full h2 hs hg hz he
  simp only [add_re,ofReal_re] at h3
  constructor <;> linarith

private theorem longer_towards (h : Pair K p q k) (hs : Row K s k)
    (hg : |s.im-r.im| = 1) (hu : Row K u x) (hx : k < x) :
    (s.im-r.im)*(r.im-u.im) ≤ 0 := by
  by_contra! he
  let d := (s.im-r.im)*(r.im-u.im)
  let t := 1 / (1+d)
  have hd : 0 < d := he
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 1+d)).mpr (by linarith)
  have h1 := hs.mix hu h.body ⟨ht.le,ht'⟩
  have h2 : (atMix s u t).im = r.im := by
    rw [atMix_im]
    have h3 : (1+d)*(s.im-r.im) = s.im-u.im := by
      rw [add_mul,one_mul,show d*(s.im-r.im) = r.im-u.im by exact gap_eq hg]
      ring
    have h4 : t*(s.im-u.im) = s.im-r.im := by
      rw [← h3,← mul_assoc,show t*(1+d) = 1 by exact div_mul_cancel₀ _ (by positivity),one_mul]
    linarith
  have h3 := h.full h1 hs (by rwa [h2]) hu.1 (by rwa [h2])
  linarith only [h3,mul_pos ht (sub_pos.mpr hx)]

theorem wide_between (h : Pair K p q k) (hK : Square K) :
    ∃ z, Row K z 2 ∧ z.im ∈ Icc p.im q.im := by
  rcases le_or_gt 2 k with hk | hk
  · exact ⟨p,h.lower.weaken h.body (by norm_num) hk,le_rfl,by linarith [h.gap]⟩
  obtain ⟨z,hz⟩ := hK.wide
  have hw := Row.two.mpr hz
  refine ⟨z,hw,?_⟩
  have h1 := h.longer_towards (r := p) h.upper (by rw [h.gap,abs_one]) hw hk
  have h2 := h.longer_towards (r := q) h.lower (by rw [abs_sub_comm,h.gap,abs_one]) hw hk
  rw [h.gap] at h1
  rw [show p.im-q.im = -1 by linarith [h.gap]] at h2
  constructor <;> linarith

theorem nestled (h : Pair K p q k) (hu : Units K u v) :
    u.im ≤ p.im ∧ q.im ≤ v.im :=
  ⟨(hu.span (h.lower.weaken h.body zero_le_one h.size)).1,
    (hu.span (h.upper.weaken h.body zero_le_one h.size)).2⟩

end
end Pessimal.Comparison.Pair
