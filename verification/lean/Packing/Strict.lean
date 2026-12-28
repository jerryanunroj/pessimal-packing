module

public import Packing.Extrema
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Inclusion monotonicity of Δ and passage from strict convexity. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory Filter Topology

variable {K L : Set ℂ} {c z : ℂ} {t d : ℝ}

theorem Body.sym_nhds (h : Body K) : sym K ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.mp h.zero_mem_interior_sym

theorem Body.sym_gauge_pos (h : Body K) (hz : z ≠ 0) : 0 < gauge (sym K) z :=
  (gauge_pos (absorbent_nhds_zero h.sym_nhds)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr h.sym_compact.isBounded)).mpr hz

theorem Body.sym_radial (h : Body K) (hz : z ≠ 0) :
    (gauge (sym K) z)⁻¹ • z ∈ frontier (sym K) := by
  have hp := h.sym_gauge_pos hz
  apply (gauge_eq_one_iff_mem_frontier h.sym_convex h.sym_nhds).mp
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hp.le), smul_eq_mul, inv_mul_cancel₀ hp.ne']

theorem Body.radial_le_one (h : Body K) (hz : z ∈ frontier (sym K))
    (h0 : 0 ≤ d) (hd : d • z ∈ sym K) : d ≤ 1 := by
  have hg := gauge_le_one_of_mem hd
  rw [gauge_smul_of_nonneg h0,smul_eq_mul,
    (gauge_eq_one_iff_mem_frontier h.sym_convex h.sym_nhds).mpr hz,mul_one] at hg
  exact hg

theorem sym_mapsTo (hf : MapsTo (fun x => c + t • x) K L) :
    MapsTo (fun z => t • z) (sym K) (sym L) := by
  rintro z ⟨p,hp,q,hq,e⟩
  refine ⟨_,hf hp,_,hf hq,?_⟩
  rw [add_sub_add_left_eq_sub, ← smul_sub, e]
  simp only [Complex.real_smul]
  ring

/-- Interpolating any short pair of chords with a common full-length chord
gives a pair at half length. -/
theorem Body.short_chords (h : Body K) (hz : z ∈ sym K) (hd : d ≤ 1)
    {p q : ℂ} (hp : Seg K (d • z) p) (hq : Seg K (d • z) q) :
    (2-d)⁻¹ * det z (p-q) ≤ F K z := by
  obtain ⟨s,hs,r,hr,e⟩ := hz
  have hh : 0 < 2-d := by linarith
  let a := (2-d)⁻¹
  let b := (1-d)*a
  have ha : 0 ≤ a := (inv_pos.mpr hh).le
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hd) ha
  have hab : a + b = 1 := by unfold b a; field_simp; ring
  have had : a*d + b*2 = 1 := by unfold b a; field_simp; ring
  have hc {x : ℂ} (hx : Seg K (d • z) x) :
      Seg K z (a • x + b • r) := by
    refine ⟨h.convex hx.1 hr ha hb hab,?_⟩
    have he : a • (x + d • z) + b • s = a • x + b • r + z := by
      rw [show s = r + (2:ℝ) • z by
        rw [show (2:ℝ) • z = 2*z by simp [Complex.real_smul], ← e]; abel,
        smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, had, one_smul]
    exact he ▸ h.convex hx.2 hs ha hb hab
  have hdet := h.det_le_F (hc hp) (hc hq)
  rw [add_sub_add_right_eq_sub,← smul_sub, show det z (a • (p-q)) = a * det z (p-q) by
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring] at hdet
  exact hdet


/-- Δ is monotone under inclusion, with the quadratic scaling factor
when the inner body has first been translated and dilated. -/
theorem Body.delta_transfer (hK : Body K) (hL : Body L)
    (ht : 0 < t) (hf : MapsTo (fun x => c + t • x) K L) :
    t^2 * delta K ≤ delta L := by
  obtain ⟨z,hz,he⟩ := hL.exists_delta
  have hz0 := hL.ne_zero_of_mem_frontier_sym hz
  let m := gauge (sym K) z
  let u := m⁻¹ • z
  let d := t * m⁻¹
  have hm : 0 < m := hK.sym_gauge_pos hz0
  have hu : u ∈ frontier (sym K) := hK.sym_radial hz0
  have hud : t • u = d • z := by unfold d u; rw [smul_smul]
  have hd : d ≤ 1 := hL.radial_le_one hz (mul_pos ht (inv_pos.mpr hm)).le
    (hud ▸ sym_mapsTo hf (hK.sym_closed.frontier_subset hu))
  obtain ⟨p,q,hp,hq,harea⟩ := hK.chordBound u hu
  have g {x : ℂ} (hx : Seg K u x) : Seg L (d • z) (c + t • x) := by
    refine ⟨hf hx.1,?_⟩
    rw [← hud,add_assoc,← smul_add]
    exact hf hx.2
  have hdet : det z ((c + t • p) - (c + t • q)) = (t*m) * det u (p-q) := by
    have eu : m • u = z := smul_inv_smul₀ hm.ne' z
    rw [add_sub_add_left_eq_sub,← smul_sub,← eu]
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hbound := hL.short_chords (hL.sym_closed.frontier_subset hz) hd (g hp) (g hq)
  rw [hdet,← mul_assoc,he] at hbound
  have hcoef : t^2 ≤ (2-d)⁻¹ * (t*m) := by
    have hd' : 0 < 2-d := by linarith
    have te : t^2 = t*m*d := by unfold d; field_simp
    rw [← div_eq_inv_mul, le_div_iff₀ hd', te, mul_assoc]
    exact mul_le_of_le_one_right (mul_pos ht hm).le (by nlinarith [sq_nonneg (d-1)])
  exact (mul_le_mul hcoef harea hK.delta_pos.le ((sq_nonneg t).trans hcoef)).trans hbound

theorem Body.delta_mono (hK : Body K) (hL : Body L) (hs : K ⊆ L) :
    delta K ≤ delta L := by
  simpa using hK.delta_transfer hL (c := 0) (t := 1) zero_lt_one
    (by intro x hx; simpa using hs hx)


private theorem norm_sq_combo_lt {x y c : ℂ} (hxy : x ≠ y) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    ‖a • (x-c) + b • (y-c)‖^2 < a * ‖x-c‖^2 + b * ‖y-c‖^2 := by
  have he : ‖a • (x-c) + b • (y-c)‖^2 =
      a * ‖x-c‖^2 + b * ‖y-c‖^2 - a*b*‖x-y‖^2 := by
    rw [show a = 1-b by linarith]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, smul_eq_mul]
    ring
  rw [he]
  exact sub_lt_self _ (mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2))

/-- An inner strictly convex body containing the dilation of ratio t about
any prescribed interior point. The defining convex function is a gauge with a
small positive quadratic term. -/
theorem Body.strict_approx (hK : Body K) (hc : c ∈ interior K) (ht : 0 < t) (ht' : t < 1) :
    ∃ L, Body L ∧ StrictConvex ℝ L ∧ L ⊆ K ∧
      MapsTo (fun x => c - t • c + t • x) K L := by
  let D := (fun x : ℂ => x+c) ⁻¹' K
  have hd : D ∈ 𝓝 (0 : ℂ) := by
    apply ContinuousAt.preimage_mem_nhds (show ContinuousAt (fun x : ℂ => x+c) 0 by fun_prop)
    rw [zero_add]
    exact mem_interior_iff_mem_nhds.mp hc
  have hd' : IsClosed D := hK.compact.isClosed.preimage (by fun_prop)
  have hv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    change a • x + b • y + c ∈ K
    rw [show a • x + b • y + c = a • (x+c) + b • (y+c) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]]
    exact hK.convex hx hy ha hb hab
  obtain ⟨R,hR⟩ := hK.compact.isBounded.subset_closedBall c
  let M := R^2 + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
  have hε : 0 < 1-t := sub_pos.mpr ht'
  let f : ℂ → ℝ := fun x => M * gauge D (x-c) + (1-t)*‖x-c‖^2
  let L := {x | f x ≤ M}
  have hf : Continuous f := by
    have hg : Continuous (fun x : ℂ => gauge D (x-c)) :=
      (continuous_gauge hv hd).comp (by fun_prop)
    unfold f
    fun_prop
  have hi {x : ℂ} (hx : f x < M) : x ∈ interior L :=
    mem_interior.mpr ⟨{y | f y < M},fun y hy => (show f y < M from hy).le, isOpen_lt hf continuous_const,hx⟩
  have hs : L ⊆ K := by
    intro x hx
    change M * gauge D (x-c) + (1-t) * ‖x-c‖^2 ≤ M at hx
    have hg : gauge D (x-c) ≤ 1 := by
      apply le_of_mul_le_mul_left _ hm
      rw [mul_one]
      exact (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))).trans hx
    have hmem := (gauge_le_one_iff_mem_closure hv hd).mp hg
    rw [hd'.closure_eq] at hmem
    change x-c+c ∈ K at hmem
    simpa using hmem
  have hl : StrictConvex ℝ L := by
    intro x hx y hy hxy a b ha hb hab
    have hg : gauge D (a • (x-c) + b • (y-c)) ≤
        a * gauge D (x-c) + b * gauge D (y-c) := by
      refine (gauge_add_le hv (absorbent_nhds_zero hd) _ _).trans_eq ?_
      rw [gauge_smul_of_nonneg ha.le, gauge_smul_of_nonneg hb.le,smul_eq_mul,smul_eq_mul]
    have hq := norm_sq_combo_lt (c := c) hxy ha hb hab
    apply hi
    calc
      _ < a * f x + b * f y := by
        unfold f
        rw [show a • x + b • y - c = a • (x-c) + b • (y-c) by
          rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]]
        linarith [mul_le_mul_of_nonneg_left hg hm.le, mul_lt_mul_of_pos_left hq hε]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
        (mul_le_mul_of_nonneg_left hy hb.le)
      _ = M := by rw [← add_mul,hab,one_mul]
  have hb : Body L :=
    ⟨hK.compact.of_isClosed_subset (isClosed_le hf continuous_const) hs,hl.convex,
      ⟨c,hi (by simpa [f] using hm)⟩⟩
  refine ⟨L,hb,hl,hs,?_⟩
  intro x hx
  change f (c - t • c + t • x) ≤ M
  have hg := gauge_le_one_of_mem (s := D) (x := x-c) (by
    change x-c+c ∈ K
    simpa using hx)
  have hnorm : ‖t • (x-c)‖^2 ≤ M := by
    have h1 : ‖x-c‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hR hx
    have h2 : ‖t • (x-c)‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht'.le).trans h1
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_add_of_nonneg_right zero_le_one)
  unfold f
  rw [show c - t • c + t • x - c = t • (x-c) by rw [smul_sub]; abel,
    gauge_smul_of_nonneg ht.le,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg ht.le) hm.le,
    mul_le_mul_of_nonneg_left hnorm hε.le]


/-- A uniform inequality for strictly convex bodies passes to all convex bodies.
This uses neither boundary regularity nor an unformalized continuity principle. -/
theorem bound_from_strict {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ K : Set ℂ, Body K → StrictConvex ℝ K → r * delta K ≤ area K)
    (K : Set ℂ) (hK : Body K) : r * delta K ≤ area K := by
  obtain ⟨c,hc⟩ := hK.interior_nonempty
  have hf : Tendsto (fun t : ℝ => r * (t^2 * delta K)) (𝓝[<] 1) (𝓝 (r * delta K)) := by
    have h' : Continuous (fun t : ℝ => r * (t^2 * delta K)) := by fun_prop
    simpa using h'.continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
  apply le_of_tendsto hf
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,eventually_mem_nhdsWithin] with t ht ht'
  obtain ⟨L,hL,hl,hs,hf⟩ := hK.strict_approx hc ht ht'
  exact (mul_le_mul_of_nonneg_left (hK.delta_transfer hL ht hf) hr).trans
    ((h L hL hl).trans (measureReal_mono hs hK.compact.measure_ne_top))

theorem universal_from_strict
    (h : ∀ K : Set ℂ, Body K → StrictConvex ℝ K → 44 / 25 * delta K ≤ area K)
    (K : Set ℂ) (hK : Body K) : 44 / 25 * delta K ≤ area K :=
  bound_from_strict (by norm_num : (0 : ℝ) ≤ 44 / 25) h K hK

end
end Pessimal

