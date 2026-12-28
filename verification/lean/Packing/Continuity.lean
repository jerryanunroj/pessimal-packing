module

public import Packing.Hausdorff

@[expose] public section

/- Hausdorff-continuous area, minimum half-length area and maximal
parallelogram area with a moving prescribed side. -/
namespace Pessimal
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K L : Set ℂ} {c y z : ℂ} {r t : ℝ}

theorem area_scale (t : ℝ) (K : Set ℂ) :
    area ((fun x => t • x) '' K) = t^2 * area K := by
  change area ((t • LinearMap.id : ℂ →ₗ[ℝ] ℂ) '' K) = _
  rw [area_linearMap_image]
  simp [det,← sq]

theorem Body.area_transfer (hL : Body L) (hf : MapsTo (fun x => c+t • x) K L) :
    t^2 * area K ≤ area L := by
  rw [← area_scale,← area_translate c,Pessimal.translate,image_image]
  exact measureReal_mono hf.image_subset hL.compact.measure_ne_top

theorem Body.F_transfer (hK : Body K) (hL : Body L)
    (hf : MapsTo (fun x => c+t • x) K L) (hz : z ∈ sym K) :
    t^2 * F K z ≤ F L (t • z) := by
  obtain ⟨p,q,hp,hq,he⟩ := hK.exists_F hz
  have hs {x : ℂ} (hx : Seg K z x) : Seg L (t • z) (c + t • x) :=
    ⟨hf hx.1,by rw [add_assoc,← smul_add]; exact hf hx.2⟩
  have hd := hL.det_le_F (hs hp) (hs hq)
  rw [add_sub_add_left_eq_sub,← smul_sub] at hd
  rw [← he]
  convert hd using 1
  simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

variable {ι : Type*} {l : Filter ι} {A : ι → Set ℂ}

theorem Body.contractions (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0)) :
    ∃ (c : ℂ) (t : ι → ℝ), Tendsto t l (𝓝 1) ∧
      ∀ᶠ i in l, 0 < t i ∧ t i ≤ 1 ∧
        MapsTo (fun x => c-t i • c+t i • x) K (A i) ∧
        MapsTo (fun x => c-t i • c+t i • x) (A i) K := by
  obtain ⟨c,hc⟩ := hK.interior_nonempty
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let t := fun i => 1 - (2*hausdorffDist K (A i))/r
  have ht : Tendsto t l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (((tendsto_const_nhds (x := (2:ℝ))).mul h).div_const r)
  refine ⟨c,t,ht,?_⟩
  filter_upwards [ht.eventually_const_lt zero_lt_one] with i hi
  refine ⟨hi,?_⟩
  rcases hausdorffDist_nonneg (s := K) (t := A i) |>.eq_or_lt with he|hp
  · have he' : K = A i :=
      (hK.compact.isClosed.hausdorffDist_zero_iff_eq (hA i).compact.isClosed
        (hK.hausdorff_finite (hA i))).mp he.symm
    have hti : t i = 1 := by simp [t,← he]
    simp [hti,he',MapsTo]
  · have hti : t i < 1 := sub_lt_self _ (div_pos (by linarith) hr)
    have hd : hausdorffDist K (A i) < (1-t i)*r := by
      rw [show (1-t i)*r = 2*hausdorffDist K (A i) by unfold t; field_simp; ring]
      linarith
    exact ⟨hti.le,hK.hausdorff_inner (hA i) hb hi.le hti hd,
      hK.hausdorff_outer (hA i) hb hi.le hti hd⟩

private theorem Body.tendsto_of_transfer (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0))
    (g : Set ℂ → ℝ) (hf : ∀ {K L : Set ℂ} {c : ℂ} {t : ℝ}, Body K → Body L → 0 < t →
      MapsTo (fun x => c+t • x) K L → t^2*g K ≤ g L) :
    Tendsto (fun i => g (A i)) l (𝓝 (g K)) := by
  obtain ⟨c,t,ht,he⟩ := hK.contractions hA h
  have h1 : Tendsto (fun i => (t i)^2 * g K) l (𝓝 (g K)) := by
    simpa using (ht.pow 2).mul (tendsto_const_nhds (x := g K))
  have h2 : Tendsto (fun i => g K / (t i)^2) l (𝓝 (g K)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := g K)).div (ht.pow 2) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [he] with i hi
    exact hf hK (hA i) hi.1 hi.2.2.1
  · filter_upwards [he] with i hi
    rw [le_div_iff₀ (pow_pos hi.1 2),mul_comm]
    exact hf (hA i) hK hi.1 hi.2.2.2

theorem Body.area_tendsto (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0)) :
    Tendsto (fun i => area (A i)) l (𝓝 (area K)) :=
  hK.tendsto_of_transfer hA h area (fun _ hL _ hf => hL.area_transfer hf)

theorem Body.delta_tendsto (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0)) :
    Tendsto (fun i => delta (A i)) l (𝓝 (delta K)) :=
  hK.tendsto_of_transfer hA h delta (fun hK hL ht hf => hK.delta_transfer hL ht hf)


theorem Body.eventually_mem (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0))
    {x : ι → ℂ} (hy : y ∈ interior K) (hx : Tendsto x l (𝓝 y)) :
    ∀ᶠ i in l, x i ∈ A i := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  filter_upwards [h.eventually_lt_const (half_pos hr),Metric.tendsto_nhds.mp hx _ (half_pos hr)]
    with i hi hxi
  apply hK.mem_of_closedBall (hA i) _ hi
  intro p hp
  apply hb
  rw [mem_closedBall] at hp ⊢
  linarith [dist_triangle p (x i) y]

theorem Body.F_tendsto (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0))
    {w : ι → ℂ} (hz : z ∈ sym K) (hw : ∀ i, w i ∈ sym (A i)) (he : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => F (A i) (w i)) l (𝓝 (F K z)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨p,q,hp,hq,hd⟩ := hK.exists_interior_det_gt hz ha
    have hv : Tendsto (fun i => det (w i) (p-q)) l (𝓝 (det z (p-q))) :=
      (show Continuous (fun x => det x (p-q)) by unfold det; fun_prop).continuousAt.tendsto.comp he
    filter_upwards [hK.eventually_mem hA h hp.1 tendsto_const_nhds,
      hK.eventually_mem hA h hp.2 (tendsto_const_nhds.add he),
      hK.eventually_mem hA h hq.1 tendsto_const_nhds,
      hK.eventually_mem hA h hq.2 (tendsto_const_nhds.add he),
      hv.eventually_const_lt hd] with i hp1 hp2 hq1 hq2 hdi
    exact hdi.trans_le ((hA i).det_le_F ⟨hp1,hp2⟩ ⟨hq1,hq2⟩)
  · intro a ha
    obtain ⟨c,t,ht,hm⟩ := hK.contractions hA h
    have hw' : Tendsto (fun i => t i • w i) l (𝓝[sym K] z) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using ht.smul he,?_⟩
      filter_upwards [hm] with i hi
      exact sym_mapsTo hi.2.2.2 (hw i)
    have h2 : Tendsto (fun i => F K (t i • w i) / (t i)^2) l (𝓝 (F K z)) := by
      have hv := (hK.F_continuousOn z hz).tendsto.comp hw'
      simpa [Pi.div_def,Function.comp_def] using hv.div (ht.pow 2) (by norm_num)
    filter_upwards [hm,h2.eventually_lt_const ha] with i hi h2i
    apply lt_of_le_of_lt _ h2i
    rw [le_div_iff₀ (pow_pos hi.1 2),mul_comm]
    exact (hA i).F_transfer hK hi.2.2.2 (hw i)

end
end Pessimal

