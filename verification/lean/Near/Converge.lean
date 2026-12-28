module

public import Near.Sample
public import Near.Normalize
public import Near.Supports
public import Near.Fan
public import Packing.Strict

@[expose] public section

/- Convergence of the radial boundary measurements and parallel chord witnesses.
Compactness identifies every limiting choice, including when the approximating
bodies have corners or flat edges. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Metric

namespace Nearby

variable {m : Shape} {M : ℕ → Shape} {K : ℕ → Set ℂ} {ρ a b : ℝ} {i : Fin 7}

private theorem pick_on_tail {α : Type*} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ a, P n a) : ∃ f : ℕ → α, ∀ᶠ n in atTop, P n (f n) := by
  classical
  let f (n : ℕ) := if he : ∃ a, P n a then he.choose else Classical.arbitrary α
  refine ⟨f,h.mono ?_⟩
  intro n hn
  rw [show f n = hn.choose by unfold f; rw [dite_eq_left hn]]
  exact hn.choose_spec

private theorem compact_unique {α : Type*} [TopologicalSpace α]
    {s : Set α} {f : ℕ → α} {x : α} (hs : IsCompact s)
    (hf : ∀ᶠ n in atTop, f n ∈ s)
    (hu : ∀ (y : α) (l : Filter ℕ), l.NeBot → l ≤ atTop → Tendsto f l (𝓝 y) → y = x) :
    Tendsto f atTop (𝓝 x) := by
  apply hs.tendsto_nhds_of_unique_mapClusterPt hf
  intro y _ hc
  exact hu y (comap f (𝓝 y) ⊓ atTop) (neBot_inf_comap_iff_map'.mpr hc)
    inf_le_right (tendsto_comap.mono_left inf_le_left)

private theorem ray_limit {l : Filter ℕ} {t : ℕ → ℝ} {c : ℝ} (i : Fin 7)
    (hm : Tendsto M l (𝓝 m)) (ht : Tendsto t l (𝓝 c)) :
    Tendsto (fun n => ray (M n) i (t n)) l (𝓝 (ray m i c)) :=
  ((tendsto_const_nhds.sub ht).smul (hm.apply_nhds i)).add (ht.smul (hm.apply_nhds _))

private theorem trial_limit {l : Filter ℕ} {t : ℕ → ℝ} {c : ℝ} (i : Fin 7)
    (hm : Tendsto M l (𝓝 m)) (ht : Tendsto t l (𝓝 c)) :
    Tendsto (fun n => trial (M n) i (t n)) l (𝓝 (trial m i c)) :=
  tendsto_const_nhds.smul ((hm.apply_nhds i).sub (ray_limit _ hm ht))

private theorem ordered_tail (h : Nearby m ρ M K) (ho : Ordered m) :
    ∀ᶠ n in atTop, Ordered (M n) := by
  unfold Ordered base
  apply eventually_all.mpr
  intro i
  have hp (j : Fin 7) (hj : 0 < det (m i) (m j)) :
      ∀ᶠ n in atTop, 0 < det (M n i) (M n j) :=
    (tendsto_det (h.tends.apply_nhds i) (h.tends.apply_nhds j)).eventually
      (eventually_gt_nhds hj)
  exact (hp _ (ho i).1).and ((hp _ (ho i).2.1).and (hp _ (ho i).2.2))

private theorem norm_bound (h : Nearby m ρ M K) (hn : ∀ j, ‖m j‖ ≤ 1) :
    ∀ᶠ n in atTop, ∀ z ∈ K n, ‖z‖ ≤ 2 := by
  filter_upwards [h.bad] with n hb
  intro z hz
  simpa only [one_add_one_eq_two] using hb.near 1 hn z hz

private theorem trace_limit (h : Nearby m ρ M K) (ho : Ordered m)
    (hh : ∀ i, ∀ z ∈ convexHull ℝ (range m), det z (side m i) ≤ base m i)
    (hn : ∀ i, ‖m i‖ ≤ 1) {g : ℕ → Heights}
    (hg : ∀ᶠ n in atTop, Traced (K n) (M n) a b (g n)) (i : Fin 7) (j : Fin 5) :
    Tendsto (fun n => g n i j) atTop (𝓝 0) := by
  let v (n : ℕ) := ray (M n) i (knot a b j)
  let w := ray m i (knot a b j)
  have hv : Tendsto v atTop (𝓝 w) := ray_limit _ h.tends tendsto_const_nhds
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (ho.ray_ne i _)
  have he : ∀ᶠ n in atTop, (1+g n i j) • v n ∈ K n :=
    hg.mono fun _ ht => ht.body.compact.isClosed.frontier_subset (ht.hit i j)
  apply compact_unique (isCompact_Icc (a := (0:ℝ)) (b := 2 / (‖w‖/2)))
  · filter_upwards [hg,he,h.norm_bound hn,hv.norm.eventually
      (eventually_gt_nhds (half_lt_self hw))] with n ht hx hb hp
    have hy := hb _ hx
    have hd := ht.nonneg i j
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1 + g n i j)] at hy
    exact ⟨hd,(le_div_iff₀ (half_pos hw)).mpr
      ((mul_le_mul (by linarith : g n i j ≤ 1 + g n i j) hp.le
         (half_pos hw).le (by linarith)).trans hy)⟩
  intro u l hl htop hu
  have hq : 0 ≤ u := ge_of_tendsto hu ((hg.filter_mono htop).mono fun _ ht => ht.nonneg i j)
  have hx : (1+u) • w ∈ convexHull ℝ (range m) :=
    limit_mem_of_close h.close (tendsto_id'.mpr htop) (he.filter_mono htop)
      ((tendsto_const_nhds.add hu).smul (hv.mono_left htop))
  have hd := hh i _ hx
  have hd' : det ((1+u) • w) (side m i) = (1+u) * base m i := by
    rw [← ray_det_side m i (knot a b j)]
    simp only [w,det,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [hd'] at hd
  exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith : u * base m i ≤ 0) (ho i).1) hq

theorem traces (h : Nearby m ρ M K) (ho : Ordered m)
    (hk : 0 < a ∧ a < b ∧ b < 1/2)
    (hh : ∀ i, ∀ z ∈ convexHull ℝ (range m), det z (side m i) ≤ base m i)
    (hn : ∀ i, ‖m i‖ ≤ 1) :
    ∃ g : ℕ → Heights, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Traced (K n) (M n) a b (g n) := by
  have he : ∀ᶠ n in atTop, ∃ g, Traced (K n) (M n) a b g := by
    filter_upwards [h.bad,h.ordered_tail ho] with n hb hn'
    exact exists_traced hb.body hb.point hn' hk
  obtain ⟨g,hg⟩ := pick_on_tail he
  exact ⟨g,tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
    (fun j => h.trace_limit ho hh hn hg i j)),hg⟩


private theorem twice_area {N : Shape} {L : Set ℂ} {g : Heights} (h : Traced L N a b g) :
    twice N ≤ 2 * area L := by
  have hs : 0 ≤ ∑ j, bonus N g a b j := by
    apply Finset.sum_nonneg
    intro j _
    have hp (k : Fin 5) : 0 ≤ high N g j k :=
      mul_nonneg (h.order j).1.le (h.nonneg j k)
    obtain ⟨ha,hab,hb⟩ := h.knots
    exact add_nonneg (add_nonneg
      (mul_nonneg (by linarith : 0 ≤ b) (add_nonneg (hp 0) (hp 4)))
      (mul_nonneg (by linarith : 0 ≤ 1/2-a) (add_nonneg (hp 1) (hp 3))))
      (mul_nonneg (by linarith : 0 ≤ 1-2*b) (hp 2))
  exact (le_add_of_nonneg_right hs).trans h.area_bound

private theorem sample_exists {N : Shape} {L : Set ℂ} {g : Heights} {t : ℝ}
    (h : Bad ρ m L N) (hg : Traced L N a b g) (hρ : 0 < ρ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hw : trial N i t ≠ 0) :
    ∃ (l : ℝ) (k p r : ℂ), Sample L N ρ i t l k p r ∧
      delta L ≤ det (l • trial N i t) (p-r) := by
  let w := trial N i t
  have hm : w ∈ sym L := by
    have hr : ray N (i+3) t ∈ L :=
      h.body.convex (h.point (i+3)) (h.point (i+3+1))
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
    refine ⟨_,h.point i,_,hr,?_⟩
    simp only [w,trial,Complex.real_smul]
    push_cast
    ring
  let l := (gauge (sym L) w)⁻¹
  have hl : 1 ≤ l := (one_le_inv₀ (h.body.sym_gauge_pos hw)).mpr
    (gauge_le_one_of_mem hm)
  have hu : l • w ∈ frontier (sym L) := h.body.sym_radial hw
  obtain ⟨p,r,hp,hr,hd⟩ := h.body.chordBound _ hu
  obtain ⟨y,hy,k,hk,he⟩ := h.body.sym_closed.frontier_subset hu
  have hw' : y-k = (2*l) • w := by
    rw [he,Complex.real_smul,Complex.real_smul]
    push_cast
    ring
  refine ⟨l,k,p,r,⟨hl,⟨hk,?_⟩,hp,hr,?_⟩,hd⟩
  · change k + (2*l) • w ∈ L
    rwa [← hw',add_sub_cancel]
  · change twice N ≤ 4 * ρ * det (l • w) (p-r)
    linarith only [twice_area hg,h.small,mul_le_mul_of_nonneg_left hd hρ.le]

private theorem seg_limit (h : Nearby m ρ M K) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {P X : ℕ → ℂ} {p x : ℂ}
    (hs : ∀ᶠ n in l, Seg (K n) (X n) (P n))
    (hp : Tendsto P l (𝓝 p)) (hx : Tendsto X l (𝓝 x)) :
    Seg (convexHull ℝ (range m)) x p :=
  ⟨limit_mem_of_close h.close (tendsto_id'.mpr hl) (hs.mono fun _ hn => hn.1) hp,
    limit_mem_of_close h.close (tendsto_id'.mpr hl) (hs.mono fun _ hn => hn.2) (hp.add hx)⟩

private theorem sample_limit (h : Nearby m ρ M K) {L : Filter ℕ} [L.NeBot]
    (hL : L ≤ atTop) {t l : ℕ → ℝ} {k p r : ℕ → ℂ} {u : ℝ} {x y z : ℂ}
    (hs : ∀ᶠ n in L, Sample (K n) (M n) ρ i (t n) (l n) (k n) (p n) (r n))
    (ht : Tendsto t L (𝓝 (1/2))) (hl : Tendsto l L (𝓝 u))
    (hk : Tendsto k L (𝓝 x)) (hp : Tendsto p L (𝓝 y)) (hr : Tendsto r L (𝓝 z)) :
    Sample (convexHull ℝ (range m)) m ρ i (1/2) u x y z := by
  have hw := trial_limit i (h.tends.mono_left hL) ht
  have hc : Continuous twice := by unfold twice base det; fun_prop
  have htw : Tendsto (fun n => twice (M n)) L (𝓝 (twice m)) :=
    (hc.tendsto m).comp (h.tends.mono_left hL)
  exact ⟨ge_of_tendsto hl (hs.mono fun _ hn => hn.length),
    h.seg_limit hL (hs.mono fun _ hn => hn.whole) hk ((tendsto_const_nhds.mul hl).smul hw),
    h.seg_limit hL (hs.mono fun _ hn => hn.top) hp (hl.smul hw),
    h.seg_limit hL (hs.mono fun _ hn => hn.bottom) hr (hl.smul hw),
    le_of_tendsto_of_tendsto htw
      (tendsto_const_nhds.mul (tendsto_det (hl.smul hw) (hp.sub hr)))
      (hs.mono fun _ hn => hn.bound)⟩


private abbrev Witness := ℝ × ℂ × ℂ × ℂ

private theorem sample_box (h : Nearby m ρ M K) (hn : ∀ i, ‖m i‖ ≤ 1)
    (hw : trial m i (1/2) ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 (1/2))) {q : ℕ → Witness}
    (hs : ∀ᶠ n in atTop, Sample (K n) (M n) ρ i (t n) (q n).1
      (q n).2.1 (q n).2.2.1 (q n).2.2.2) :
    ∃ s : Set Witness, IsCompact s ∧ ∀ᶠ n in atTop, q n ∈ s := by
  let d := ‖trial m i (1/2)‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hw)
  have hd' : d < ‖trial m i (1/2)‖ := half_lt_self (norm_pos_iff.mpr hw)
  let B := closedBall (0:ℂ) 2
  have hB : IsCompact B := isCompact_closedBall _ _
  refine ⟨Icc 1 (4 / d) ×ˢ (B ×ˢ (B ×ˢ B)),
    isCompact_Icc.prod (hB.prod (hB.prod hB)),?_⟩
  filter_upwards [hs,h.norm_bound hn,(trial_limit i h.tends ht).norm.eventually
    (eventually_gt_nhds hd')] with n he hb hl
  have hm {z : ℂ} (hz : z ∈ K n) : z ∈ B := by
    rw [show B = closedBall (0:ℂ) 2 from rfl,mem_closedBall,dist_zero_right]
    exact hb z hz
  refine ⟨⟨he.length,(le_div_iff₀ hd).mpr ?_⟩,hm he.whole.1,hm he.top.1,hm he.bottom.1⟩
  have hu : 0 ≤ (q n).1 := zero_le_one.trans he.length
  have hx : ‖(q n).1 • trial (M n) i (t n)‖ ≤ 4 := by
    have hh := norm_sub_le ((q n).2.2.1 + (q n).1 • trial (M n) i (t n)) (q n).2.2.1
    rw [add_sub_cancel_left] at hh
    exact hh.trans (by linarith only [hb _ he.top.2,hb _ he.top.1])
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu] at hx
  exact (mul_le_mul_of_nonneg_left hl.le hu).trans hx

/-- The extremal parallel chords can be selected jointly with a diameter.
Their limits are forced by rigidity at the model heptagon. -/
theorem samples_delta (h : Nearby m ρ M K) {g : ℕ → Heights}
    (htr : ∀ᶠ n in atTop, Traced (K n) (M n) a b (g n))
    (hρ : 0 < ρ) (hn : ∀ i, ‖m i‖ ≤ 1) {i : Fin 7}
    (hr : Rigid m ρ b i) (hw : trial m i (1/2) ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 (1/2))) :
    ∃ (l : ℕ → ℝ) (k p r : ℕ → ℂ),
      Tendsto l atTop (𝓝 1) ∧ Tendsto k atTop (𝓝 (ray m (i+3) (1/2))) ∧
      Tendsto p atTop (𝓝 (ray m (i+2) b)) ∧ Tendsto r atTop (𝓝 (ray m (i+4) (1-b))) ∧
      ∀ᶠ n in atTop, Sample (K n) (M n) ρ i (t n) (l n) (k n) (p n) (r n) ∧
        delta (K n) ≤ det (l n • trial (M n) i (t n)) (p n-r n) := by
  have he : ∀ᶠ n in atTop, ∃ u : Witness,
      Sample (K n) (M n) ρ i (t n) u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      delta (K n) ≤ det (u.1 • trial (M n) i (t n)) (u.2.2.1-u.2.2.2) := by
    filter_upwards [h.bad,htr,ht.eventually (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (1:ℝ)/2 < 1)),(trial_limit i h.tends ht).eventually
      (eventually_ne_nhds hw)] with n hb hg hn' hw'
    obtain ⟨l,k,p,r,hs⟩ := sample_exists hb hg hρ hn' hw'
    exact ⟨(l,k,p,r),hs⟩
  obtain ⟨q,hq⟩ := pick_on_tail he
  have hq' := hq.mono fun _ h => h.1
  obtain ⟨s,hc,hb⟩ := h.sample_box hn hw ht (q := q) hq'
  have hlim : Tendsto q atTop
      (𝓝 (1,ray m (i+3) (1/2),ray m (i+2) b,ray m (i+4) (1-b))) := by
    apply compact_unique hc hb
    rintro ⟨u,x,y,z⟩ L hL htop hu
    have hs := h.sample_limit htop (hq'.filter_mono htop) (ht.mono_left htop)
      hu.fst_nhds hu.snd_nhds.fst_nhds hu.snd_nhds.snd_nhds.fst_nhds
      hu.snd_nhds.snd_nhds.snd_nhds
    obtain ⟨h1,h2,h3,h4⟩ := hr _ _ _ _ hs
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  exact ⟨_,_,_,_,hlim.fst_nhds,hlim.snd_nhds.fst_nhds,hlim.snd_nhds.snd_nhds.fst_nhds,
    hlim.snd_nhds.snd_nhds.snd_nhds,hq⟩

theorem samples (h : Nearby m ρ M K) {g : ℕ → Heights}
    (htr : ∀ᶠ n in atTop, Traced (K n) (M n) a b (g n))
    (hρ : 0 < ρ) (hn : ∀ i, ‖m i‖ ≤ 1) {i : Fin 7}
    (hr : Rigid m ρ b i) (hw : trial m i (1/2) ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 (1/2))) :
    ∃ (l : ℕ → ℝ) (k p r : ℕ → ℂ),
      Tendsto l atTop (𝓝 1) ∧ Tendsto k atTop (𝓝 (ray m (i+3) (1/2))) ∧
      Tendsto p atTop (𝓝 (ray m (i+2) b)) ∧ Tendsto r atTop (𝓝 (ray m (i+4) (1-b))) ∧
      ∀ᶠ n in atTop, Sample (K n) (M n) ρ i (t n) (l n) (k n) (p n) (r n) := by
  obtain ⟨l,k,p,r,hl,hk,hp,hr',hs⟩ := h.samples_delta htr hρ hn hr hw ht
  exact ⟨l,k,p,r,hl,hk,hp,hr',hs.mono fun _ hb => hb.1⟩

end Nearby
end
end Pessimal.Near
