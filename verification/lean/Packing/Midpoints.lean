module

public import Packing.Extrema
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Separation for the Kuperberg--Kuperberg packing without a smoothness
assumption or a choice of leftmost extreme chords. The midpoint of any
interior point with the ends of a full chord gives an interior half chord. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {z r p q x y : ℂ}

/-- A half-length parallelogram together with a full chord witness. -/
structure HalfFrame (K : Set ℂ) (z r p q : ℂ) : Prop where
  body : Body K
  direction : z ∈ frontier (sym K)
  full : Seg K (2*z) r
  high : Seg K z p
  low : Seg K z q
  maximal : det z (p-q) = F K z

theorem Body.exists_halfFrame (h : Body K) (hz : z ∈ frontier (sym K)) :
    ∃ r p q, HalfFrame K z r p q := by
  obtain ⟨p,q,hp,hq,he⟩ := h.exists_F (h.sym_closed.frontier_subset hz)
  obtain ⟨s,hs,r,hr,e⟩ := h.sym_closed.frontier_subset hz
  exact ⟨r,p,q,h,hz,⟨hr,by rw [← e,add_sub_cancel]; exact hs⟩,hp,hq,he⟩

private theorem interior_shift {x v : ℂ} (hx : x ∈ interior K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • v ∈ interior K :=
  mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
    (show Continuous (fun t : ℝ => x + t • v) by fun_prop)).mem_nhds (by simpa using hx))

private theorem slide_start (h : Body K) (hx : Seg K z x)
    {a : ℝ} (ha : a ≤ 0) (hi : x + a • z ∈ interior K) :
    ∃ t : ℝ, Seg (interior K) z (x + t • z) := by
  have hb : 0 < 1-a := by linarith
  have hx0 : x ∈ interior K := by
    have e : (1-a)⁻¹ • (x + a • z) + (1-(1-a)⁻¹) • (x+z) = x := by
      have he : (1-a)⁻¹*a + (1-(1-a)⁻¹) = 0 := by field_simp; ring
      rw [smul_add,smul_add,smul_smul,add_add_add_comm,← add_smul,← add_smul,he,
        zero_smul,add_zero,add_sub_cancel,one_smul]
    rw [← e]
    exact h.convex.combo_interior_self_mem_interior hi hx.2 (inv_pos.mpr hb)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) (by ring)
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hs',hf⟩ :=
    (eventually_mem_nhdsWithin.and (hg.and (interior_shift (v := -z) hx0))).exists
  have hs0 : 0 < s := hs
  refine ⟨-s,by rwa [neg_smul,← smul_neg],?_⟩
  rw [show x + (-s) • z + z = s • x + (1-s) • (x+z) by
    rw [neg_smul,sub_smul,one_smul,smul_add]; abel]
  exact h.convex.combo_interior_self_mem_interior hx0 hx.2 hs0 (sub_nonneg.mpr hs'.le) (by ring)

/-- If there is any interior point at integral displacement along the line
of a half chord, the line admits a half chord with both ends interior. -/
theorem Body.slide_of_integer (h : Body K) (hx : Seg K z x) (i : ℤ)
    (hi : x + (i:ℝ) • z ∈ interior K) :
    ∃ t : ℝ, Seg (interior K) z (x + t • z) := by
  by_cases h0 : i ≤ 0
  · exact slide_start h hx (by exact_mod_cast h0) hi
  have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ i by omega)
  have hs : Seg K (-z) (x+z) := ⟨hx.2,by simpa using hx.1⟩
  have hg : (x+z) + (1-(i:ℝ)) • (-z) ∈ interior K := by
    rw [smul_neg,sub_smul,one_smul]
    convert hi using 1
    abel
  obtain ⟨t,ht,ht'⟩ := slide_start h hs (sub_nonpos.mpr h1) hg
  refine ⟨-t,?_,?_⟩
  · convert ht' using 1
    rw [smul_neg,neg_smul]
    abel
  · convert ht using 1
    rw [smul_neg,neg_smul]
    abel

namespace HalfFrame

theorem positive (h : HalfFrame K z r p q) : 0 < F K z :=
  h.body.F_pos (h.body.sym_closed.frontier_subset h.direction)
    (h.body.ne_zero_of_mem_frontier_sym h.direction)

theorem chord_bounds (h : HalfFrame K z r p q) (hx : Seg K z x) :
    0 ≤ det z (x-q) ∧ det z (x-q) ≤ F K z := by
  refine ⟨?_,h.body.det_le_F hx h.low⟩
  have he := h.body.det_le_F h.high hx
  have hd : det z (p-q) = det z (p-x) + det z (x-q) := by
    simp only [det,Complex.sub_re,Complex.sub_im]
    ring
  linarith [h.maximal]

theorem interior_chord_bounds (h : HalfFrame K z r p q) (hx : Seg (interior K) z x) :
    0 < det z (x-q) ∧ det z (x-q) < F K z := by
  have g (v : ℂ) : ∃ t : ℝ, 0 < t ∧ Seg K z (x + t • v) := by
    obtain ⟨t,ht,h1,h2⟩ := (eventually_mem_nhdsWithin.and
      ((interior_shift (v := v) hx.1).and (interior_shift (v := v) hx.2))).exists
    exact ⟨t,ht,interior_subset h1,by rw [add_right_comm]; exact interior_subset h2⟩
  obtain ⟨a,ha,hsa⟩ := g (q-p)
  obtain ⟨b,hb,hsb⟩ := g (p-q)
  have ea : det z (x + a • (q-p) - q) = det z (x-q) - a * F K z := by
    rw [← h.maximal]
    simp only [det,Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,smul_eq_mul]
    ring
  have eb : det z (x + b • (p-q) - q) = det z (x-q) + b * F K z := by
    rw [← h.maximal]
    simp only [det,Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,smul_eq_mul]
    ring
  exact ⟨by linarith [(h.chord_bounds hsa).1,mul_pos ha h.positive],
    by linarith [(h.chord_bounds hsb).2,mul_pos hb h.positive]⟩


private theorem midpoint_eq (r x z : ℂ) :
    (1/2:ℝ) • x + (1/2:ℝ) • r + z = (1/2:ℝ) • x + (1/2:ℝ) • (r+2*z) := by
  simp only [Complex.real_smul]
  push_cast
  ring

theorem full_bounds (h : HalfFrame K z r p q) :
    0 ≤ det z (r-q) ∧ det z (r-q) ≤ F K z := by
  apply h.chord_bounds
  refine ⟨h.full.1,?_⟩
  have he : (1/2:ℝ) • r + (1/2:ℝ) • r = r := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have h1 := midpoint_eq r r z
  rw [he] at h1
  rw [h1]
  exact h.body.convex h.full.1 h.full.2 (by norm_num) (by norm_num) (by norm_num)

/-- All interior points lie in a strip twice as wide as the half-chord strip.
The position of that strip is fixed by the full chord. -/
theorem strip (h : HalfFrame K z r p q) (hx : x ∈ interior K) :
    0 < det z (x-q) + det z (r-q) ∧ det z (x-q) + det z (r-q) < 2 * F K z := by
  have hm {s : ℂ} (hs : s ∈ K) : (1/2:ℝ) • x + (1/2:ℝ) • s ∈ interior K :=
    h.body.convex.combo_interior_self_mem_interior hx hs (by norm_num) (by norm_num) (by norm_num)
  have hh : Seg (interior K) z ((1/2:ℝ) • x + (1/2:ℝ) • r) :=
    ⟨hm h.full.1,by rw [midpoint_eq]; exact hm h.full.2⟩
  have he : det z (x-q) + det z (r-q) =
      2 * det z ((1/2:ℝ) • x + (1/2:ℝ) • r - q) := by
    simp only [det,Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,smul_eq_mul]
    ring
  rw [he]
  obtain ⟨ha,hb⟩ := h.interior_chord_bounds hh
  constructor <;> linarith

theorem integer_excluded (h : HalfFrame K z r p q) (i j : ℤ) :
    q + ((i:ℝ) • z + (j:ℝ) • (p-q)) ∉ interior K := by
  intro hx
  have he : det z (q + ((i:ℝ) • z + (j:ℝ) • (p-q)) - q) = j * F K z := by
    rw [← h.maximal]
    simp only [det,Complex.smul_re,Complex.smul_im,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,smul_eq_mul]
    ring
  obtain ⟨ha,hb⟩ := h.strip hx
  rw [he] at ha hb
  obtain ⟨hr,hr'⟩ := h.full_bounds
  have hj : j = 0 ∨ j = 1 := by
    have h0 : (-1:ℝ) < j := lt_of_mul_lt_mul_right (by linarith : -1 * F K z < j * F K z)
      h.positive.le
    have h1 : (j:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith : j * F K z < 2 * F K z)
      h.positive.le
    have h0' : (-1:ℤ) < j := by exact_mod_cast h0
    have h1' : j < 2 := by exact_mod_cast h1
    omega
  have g {u : ℂ} (hu : Seg K z u) (hi : u + (i:ℝ) • z ∈ interior K) :
      0 < det z (u-q) ∧ det z (u-q) < F K z := by
    obtain ⟨t,ht⟩ := h.body.slide_of_integer hu i hi
    have hd := h.interior_chord_bounds ht
    rwa [show det z (u + t • z - q) = det z (u-q) by
      simp only [det,Complex.smul_re,Complex.smul_im,Complex.add_re,
        Complex.add_im,Complex.sub_re,Complex.sub_im,smul_eq_mul]
      ring] at hd
  rcases hj with rfl|rfl
  · have hn := (g h.low (by simpa using hx)).1
    simp [det] at hn
  · rw [Int.cast_one,one_smul,add_comm ((i:ℝ) • z),← add_assoc,add_sub_cancel] at hx
    exact h.maximal.not_lt (g h.high hx).2

private theorem exceeds_full (h : HalfFrame K z r p q) (hx : x ∈ interior K) (hy : y ∈ K)
    {d : ℝ} (hd : 1 ≤ d) (he : x-y = 2*(d • z)) : False := by
  have h0 : 0 < d := by linarith
  have hi : d • z ∈ interior (sym K) := interior_sym_of_endpoints hx hy he
  apply h.direction.2
  have hc := h.body.sym_convex.combo_interior_self_mem_interior hi
    (interior_subset h.body.zero_mem_interior_sym) (inv_pos.mpr h0)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd)) (by ring)
  rwa [smul_zero,add_zero,inv_smul_smul₀ h0.ne'] at hc

theorem same_copy (h : HalfFrame K z r p q) (hx : x ∈ interior K) (hy : y ∈ interior K)
    {i j : ℤ} (he : x-y = 2*((i:ℝ) • z + (j:ℝ) • (p-q))) : i = 0 ∧ j = 0 := by
  obtain ⟨h1,h2⟩ := h.strip hx
  obtain ⟨h3,h4⟩ := h.strip hy
  have hh : det z (x-q) - det z (y-q) = 2 * (j * F K z) := by
    rw [show det z (x-q) - det z (y-q) = det z (x-y) by
      simp only [det,Complex.sub_re,Complex.sub_im]; ring, he,← h.maximal]
    simp [det]
    ring
  have hj : j = 0 := by
    have hp : (j:ℝ) < 1 := lt_of_mul_lt_mul_right
      (by linarith : j * F K z < 1 * F K z) h.positive.le
    have hn : (-1:ℝ) < j := lt_of_mul_lt_mul_right
      (by linarith : -1 * F K z < j * F K z) h.positive.le
    have hpos : j < 1 := by exact_mod_cast hp
    have hneg : (-1:ℤ) < j := by exact_mod_cast hn
    omega
  refine ⟨?_,hj⟩
  rw [hj,Int.cast_zero,zero_smul,add_zero] at he
  rcases lt_trichotomy i 0 with hi|hi|hi
  · have hn : (1:ℝ) ≤ -(i:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ -i by omega)
    exfalso
    apply h.exceeds_full hy (interior_subset hx) hn
    rw [← neg_sub,he,neg_smul,mul_neg]
  · exact hi
  · have hp : (1:ℝ) ≤ i := by exact_mod_cast (show (1:ℤ) ≤ i by omega)
    exact (h.exceeds_full hx (interior_subset hy) hp he).elim

end HalfFrame
end
end Pessimal

