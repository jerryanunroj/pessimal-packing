module

public import Universal.Variation
public import Universal.Interior
import Mathlib.Tactic.Module

@[expose] public section

/- Continuous motion of the two extremal chords in a strictly convex body. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {p q z w : ℂ}

theorem tendsto_det {α : Type*} {l : Filter α} {f g : α → ℂ}
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 w)) :
    Tendsto (fun t => det (f t) (g t)) l (𝓝 (det z w)) := by
  exact ((Complex.continuous_re.continuousAt.tendsto.comp hf).mul
    (Complex.continuous_im.continuousAt.tendsto.comp hg)).sub
    ((Complex.continuous_im.continuousAt.tendsto.comp hf).mul
      (Complex.continuous_re.continuousAt.tendsto.comp hg))

open scoped Classical in
def chordStarts (K : Set ℂ) (u : ℂ) : ℂ × ℂ :=
  if h : ∃ a : ℂ × ℂ, ChordPair K u a.1 a.2 then h.choose else 0

theorem ChordPair.chordStarts_eventually (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) :
    ∀ᶠ u in 𝓝 z, ChordPair K u (chordStarts K u).1 (chordStarts K u).2 := by
  filter_upwards [h.eventual_larger hs h.pos] with u hu
  obtain ⟨x,y,hx,hy,he⟩ := hu
  obtain ⟨a,b,hab⟩ := hK.chordPair_of_pos hx hy he
  have he' : ∃ t : ℂ × ℂ, ChordPair K u t.1 t.2 := ⟨(a,b),hab⟩
  rw [chordStarts, dite_eq_left he']
  exact he'.choose_spec

theorem ChordPair.chordStarts_tendsto (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) :
    Tendsto (chordStarts K) (𝓝 z) (𝓝 (p,q)) := by
  have he := h.chordStarts_eventually hK hs
  apply (hK.compact.prod hK.compact).tendsto_nhds_of_unique_mapClusterPt
  · exact he.mono fun _ hu => ⟨hu.top.1,hu.bot.1⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩ hc
  let l := comap (chordStarts K) (𝓝 (a,b)) ⊓ 𝓝 z
  have : NeBot l := neBot_inf_comap_iff_map'.mpr hc
  have hl : l ≤ 𝓝 z := inf_le_right
  have hm : Tendsto (chordStarts K) l (𝓝 (a,b)) := tendsto_comap.mono_left inf_le_left
  have hu : Tendsto (fun u => u) l (𝓝 z) := tendsto_id'.mpr hl
  have ht : Seg K z a :=
    ⟨ha,hK.compact.isClosed.mem_of_tendsto (hm.fst_nhds.add hu)
      ((he.filter_mono hl).mono fun _ hv => hv.top.2)⟩
  have hd : Seg K z b :=
    ⟨hb,hK.compact.isClosed.mem_of_tendsto (hm.snd_nhds.add hu)
      ((he.filter_mono hl).mono fun _ hv => hv.bot.2)⟩
  have hf : det z (p-q) ≤ det z (a-b) := by
    by_contra! hlt
    obtain ⟨r,hr,hr'⟩ := exists_between hlt
    have hg := tendsto_det hu (hm.fst_nhds.sub hm.snd_nhds)
    obtain ⟨u,hu',hu'',x,y,hx,hy,hxy⟩ := ((he.filter_mono hl).and
      ((hg.eventually (eventually_lt_nhds hr)).and
        ((h.eventual_larger hs hr').filter_mono hl))).exists
    exact (not_lt_of_ge (hu'.best _ _ hx hy)) (hu''.trans hxy)
  have hp : ChordPair K z a b :=
    ⟨ht,hd,h.pos.trans_le hf,fun x y hx hy => (h.best _ _ hx hy).trans hf⟩
  exact Prod.ext (hp.unique hK hs h).1 (hp.unique hK hs h).2

theorem ChordPair.exists_extension (h : ChordPair K z p q) (hs : StrictConvex ℝ K) :
    ∃ r : ℝ, 0 < r ∧ q+z+r • z+(1/2:ℝ) • (p-q) ∈ interior K := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hne : p+z ≠ q+z := fun he => h.ne (add_right_cancel he)
  have he : q+z+((0:ℝ) • z)+(1/2:ℝ) • (p-q) ∈ interior K := by
    convert hs h.top.2 h.bot.2 hne hh hh (by norm_num) using 1
    module
  have hc : Continuous (fun r : ℝ => q+z+r • z+(1/2:ℝ) • (p-q)) := by fun_prop
  have hm := ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (eventually_mem_set.mpr (isOpen_interior.mem_nhds he))
  exact ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and hm).exists

def chordDiff (K : Set ℂ) (u : ℂ) := (chordStarts K u).1 - (chordStarts K u).2

theorem ChordPair.chordDiff_tendsto (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) :
    Tendsto (chordDiff K) (𝓝 z) (𝓝 (p-q)) := by
  have ht := h.chordStarts_tendsto hK hs
  exact ht.fst_nhds.sub ht.snd_nhds


theorem ChordPair.cov_bounds (h : ChordPair K z p q) (hK : Body K)
    (hs : StrictConvex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 z,
      (det (chordDiff K u) (u-z) - C*(det (chordDiff K u) (u-z))^2 ≤
        covArea K u - covArea K z) ∧
      (covArea K u - covArea K z ≤
        det (p-q) (u-z) + C*(det (p-q) (u-z))^2) := by
  obtain ⟨r,hr,he⟩ := h.exists_extension hs
  have hp := half_pos h.pos
  have hl := half_lt_self h.pos
  let C := 2/(r*(det z (p-q)/2))
  refine ⟨C,div_pos two_pos (mul_pos hr hp),?_⟩
  have hc (a : ℝ) (ha : det z (p-q)/2 < a) : 2/(r*a) ≤ C :=
    div_le_div_of_nonneg_left two_pos.le (mul_pos hr hp)
      (mul_le_mul_of_nonneg_left ha.le hr.le)
  have ht := h.chordStarts_tendsto hK hs
  have hu : Tendsto (fun u => u) (𝓝 z) (𝓝 z) := tendsto_id
  have hh : Tendsto (fun u => (chordStarts K u).2 + u + r • u + (1/2:ℝ) • chordDiff K u)
      (𝓝 z) (𝓝 (q+z+r • z+(1/2:ℝ) • (p-q))) :=
    ((ht.snd_nhds.add hu).add (tendsto_const_nhds.smul hu)).add
      (tendsto_const_nhds.smul (h.chordDiff_tendsto hK hs))
  have hd := tendsto_det hu (h.chordDiff_tendsto hK hs)
  filter_upwards [hh.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp he)),
    hd.eventually (eventually_gt_nhds hl), h.chordStarts_eventually hK hs]
    with u hu' hm hn
  constructor
  · have hv := hn.cov_estimate hK hs hr hu' z
    have he' : det (chordDiff K u) (z-u) = -det (chordDiff K u) (u-z) := by
      simp only [det, Complex.sub_re, Complex.sub_im]
      ring
    change covArea K z - covArea K u ≤ det (chordDiff K u) (z-u) +
      2/(r*det u (chordDiff K u))*(det (chordDiff K u) (z-u))^2 at hv
    rw [he',neg_sq] at hv
    linarith [mul_le_mul_of_nonneg_right (hc _ hm) (sq_nonneg (det (chordDiff K u) (u-z)))]
  · exact (h.cov_estimate hK hs hr (interior_subset he) u).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (hc _ hl) (sq_nonneg _)) _)

end
end Pessimal
