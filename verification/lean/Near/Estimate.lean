module

public import Near.Objective
public import Near.Converge

@[expose] public section

/- A directional upper bound for the area of the extremal parallel
chords. Five supporting-line residuals account for the effect of the
body outside the inscribed polygon. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology Heptagon

namespace Nearby

variable {m N : Shape} {L : Set ℂ} {M : ℕ → Shape} {K : ℕ → Set ℂ}
  {a b l : ℝ} {i : Fin 7} {k p r : ℂ}

private def excess (N : Shape) (i : Fin 7) (x : ℂ) : ℝ :=
  det x (side N i) - base N i

private theorem cramer (x u v z : ℂ) (h : det u v ≠ 0) :
    det z x = (-det z v / det u v) * det x u + (det z u / det u v) * det x v := by
  field_simp
  unfold det
  ring

private theorem excess_shift (N : Shape) (j : Fin 7) (p z : ℂ) (l : ℝ) :
    excess N j (p + l • z) = det p (side N j) + l * det z (side N j) - base N j := by
  simp only [excess,det,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem expand (N : Shape) (i : Fin 7) (l : ℝ) (p r : ℂ)
    (hT : 0 < denT N i) (hB : 0 < denB N i) :
    det (l • w N i) (p-r) =
      l * linear N i - l^2 * quad N i +
      l * (topA N i * excess N (i+1) (p + l • w N i) + topB N i * excess N (i+2) p +
        lowA N i * excess N (i+5) (r + l • w N i) + lowB N i * excess N (i+4) r) := by
  have ht : det (w N i) p =
      topA N i * det p (side N (i+1)) + topB N i * det p (side N (i+2)) :=
    cramer p _ _ _ hT.ne'
  have hb : det (w N i) r =
      -(lowB N i * det r (side N (i+4)) + lowA N i * det r (side N (i+5))) := by
    rw [cramer r (side N (i+4)) (side N (i+5)) (w N i) hB.ne']
    unfold lowB lowA denB
    ring
  have hs : det (l • w N i) (p-r) = l * (det (w N i) p - det (w N i) r) := by
    simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,Complex.sub_im]
    ring
  rw [hs,ht,hb,excess_shift,excess_shift]
  unfold excess linear quad
  ring

private theorem width_le {ρ : ℝ} (h : Bad ρ m L N)
    (hw : k + (2*l) • w N i ∈ L) :
    (l-1) * width N i ≤ excess N (i+3) k := by
  have hn : N (i+3) - N (i+4) = -side N (i+3) := by
    unfold side
    rw [add_assoc,show (3:Fin 7) + 1 = 4 by decide,neg_sub]
  have hs := h.support i _ hw
  rw [hn] at hs
  have hp (x z : ℂ) : det x (-z) = -det x z := by
    simp only [det,Complex.neg_re,Complex.neg_im]; ring
  rw [hp,hp,neg_le_neg_iff] at hs
  have hd : det (N i) (side N (i+3)) =
      2*det (w N i) (side N (i+3)) + base N (i+3) := by
    rw [← ray_det_side N (i+3) (tilt N i)]
    simp only [w,trial,det,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,Complex.sub_im]
    ring
  have he := excess_shift N (i+3) k (w N i) (2*l)
  unfold excess at he
  unfold width excess
  linarith only [he,hs,hd]

private theorem direction_bound {ρ : ℝ} (h : Bad ρ m L N)
    (hw : k + (2*l) • w N i ∈ L)
    (hT : 0 < denT N i) (hB : 0 < denB N i) (hd : 0 < width N i)
    (hq : 0 < quad N i) (hm : 0 < middle N i) :
    det (l • w N i) (p-r) ≤ score N i + middle N i * excess N (i+3) k +
      l * (topA N i * excess N (i+1) (p + l • w N i) + topB N i * excess N (i+2) p +
        lowA N i * excess N (i+5) (r + l • w N i) + lowB N i * excess N (i+4) r) := by
  have hm' := mul_le_mul_of_nonneg_left (width_le h hw) hm.le
  have he : middle N i * width N i = linear N i - 2*quad N i :=
    div_mul_cancel₀ _ hd.ne'
  rw [mul_left_comm,he] at hm'
  rw [expand N i l p r hT hB,add_le_add_iff_right]
  unfold score
  linarith only [hm',mul_nonneg (sq_nonneg (l-1)) hq.le]


private theorem roof_tail {g : ℕ → Heights} (hM : Tendsto M atTop (𝓝 m))
    (htr : ∀ᶠ n in atTop, Traced (K n) (M n) a b (g n))
    (ho : Ordered m) (hk : 0 < a ∧ a < b ∧ b < 1/2) (i : Fin 7) (j : Fin 5)
    {u : ℕ → ℝ} {x : ℕ → ℂ} {c q : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) (hc : 0 < c) (hq : c < q)
    (hx : Tendsto x atTop (𝓝 (ray m i (knot a b j))))
    (hm : ∀ᶠ n in atTop, x n ∈ K n) :
    ∀ᶠ n in atTop, u n * excess (M n) i (x n) ≤ q * high (M n) (g n) i j := by
  have hr := reach_tendsto_ray ho i (knot_mem hk j) hM tendsto_const_nhds hx
  have hd := hu.mul hr
  rw [mul_one] at hd
  filter_upwards [htr,hm,hu.eventually (eventually_gt_nhds hc),
    hd.eventually (eventually_lt_nhds hq)] with n ht hn hp hq'
  apply (mul_le_mul_of_nonneg_left (ht.roof i j hn) hp.le).trans
  rw [mul_comm (high _ _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq'.le (ht.high_nonneg i j)

private theorem scaled_limit {l f : ℕ → ℝ} {c : ℝ}
    (hl : Tendsto l atTop (𝓝 1)) (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => 4*density*l n * f n) atTop (𝓝 (4*density*c)) := by
  simpa only [mul_one] using (((tendsto_const_nhds (x := 4*density)).mul hl).mul hf)

private theorem tilt_limit (hM : Tendsto M atTop (𝓝 m)) (i : Fin 7)
    (ht : tilt m i = 1/2) : Tendsto (fun n => tilt (M n) i) atTop (𝓝 (1/2)) := by
  have hc : Continuous (fun u => tilt u i) := by unfold tilt scalar ray mix side; fun_prop
  rw [← ht]
  exact (hc.tendsto m).comp hM


/-- The loss in one direction is paid for by the five radial
measurements adjacent to the limiting diameter and its parallel chords. -/
theorem estimate (h : Nearby m density M K) {g : ℕ → Heights}
    (htr : ∀ᶠ n in atTop, Traced (K n) (M n) a b (g n))
    (hρ : 0 < density) (hn : ∀ i, ‖m i‖ ≤ 1) (ho : Ordered m)
    (hk : 0 < a ∧ a < b ∧ b < 1/2) (i : Fin 7) (hr : Rigid m density b i)
    (hw : trial m i (1/2) ≠ 0) (ht : tilt m i = 1/2)
    (he : ray m (i+2) b + trial m i (1/2) = ray m (i+1) a)
    (hf : ray m (i+4) (1-b) + trial m i (1/2) = ray m (i+5) (1-a))
    (hc : Conditions m i) :
    ∀ᶠ n in atTop, loss (M n) i + (∑ j, bonus (M n) (g n) a b j) ≤ cost (M n) (g n) i := by
  obtain ⟨l,k,p,r,hl,hk',hp,hr',hs⟩ :=
    h.samples_delta htr hρ hn hr hw (tilt_limit h.tends i ht)
  have hW : Tendsto (fun n => w (M n) i) atTop (𝓝 (w m i)) := by
    have hc' : Continuous (fun u => w u i) := by
      unfold w trial tilt scalar ray mix side
      fun_prop
    exact (hc'.tendsto m).comp h.tends
  have hside (j : Fin 7) : Tendsto (fun n => side (M n) j) atTop (𝓝 (side m j)) :=
    (h.tends.apply_nhds _).sub (h.tends.apply_nhds _)
  have hbase (j : Fin 7) : Tendsto (fun n => base (M n) j) atTop (𝓝 (base m j)) :=
    tendsto_det (h.tends.apply_nhds _) (h.tends.apply_nhds _)
  have hdT : Tendsto (fun n => denT (M n) i) atTop (𝓝 (denT m i)) :=
    tendsto_det (hside _) (hside _)
  have hdB : Tendsto (fun n => denB (M n) i) atTop (𝓝 (denB m i)) :=
    tendsto_det (hside _) (hside _)
  have hd (j : Fin 7) := tendsto_det hW (hside j)
  have hwid : Tendsto (fun n => width (M n) i) atTop (𝓝 (width m i)) :=
    tendsto_const_nhds.mul (hd _)
  have hA : Tendsto (fun n => topA (M n) i) atTop (𝓝 (topA m i)) :=
    (hd _).neg.div hdT hc.denT_pos.ne'
  have hB : Tendsto (fun n => topB (M n) i) atTop (𝓝 (topB m i)) :=
    (hd _).div hdT hc.denT_pos.ne'
  have hC : Tendsto (fun n => lowA (M n) i) atTop (𝓝 (lowA m i)) :=
    (hd _).neg.div hdB hc.denB_pos.ne'
  have hD : Tendsto (fun n => lowB (M n) i) atTop (𝓝 (lowB m i)) :=
    (hd _).div hdB hc.denB_pos.ne'
  have hlin : Tendsto (fun n => linear (M n) i) atTop (𝓝 (linear m i)) :=
    (((hA.mul (hbase _)).add (hB.mul (hbase _))).add (hC.mul (hbase _))).add (hD.mul (hbase _))
  have hq : Tendsto (fun n => quad (M n) i) atTop (𝓝 (quad m i)) :=
    (hA.mul (hd _)).add (hC.mul (hd _))
  have hmid : Tendsto (fun n => middle (M n) i) atTop (𝓝 (middle m i)) :=
    (hlin.sub (tendsto_const_nhds.mul hq)).div hwid hc.width_pos.ne'
  have hw' := hl.smul hW
  rw [one_smul,show w m i = trial m i (1/2) by rw [w,ht]] at hw'
  have he' := hp.add hw'
  have hf' := hr'.add hw'
  rw [he] at he'
  rw [hf] at hf'
  have hρ' : 0 < 4*density := by positivity
  have eA := roof_tail h.tends htr ho hk (i+1) 0
    (scaled_limit hl hA) (mul_pos hρ' hc.topA_pos) hc.topA_lt he'
    (hs.mono fun _ h => h.1.top.2)
  have eB := roof_tail h.tends htr ho hk (i+2) 1
    (scaled_limit hl hB) (mul_pos hρ' hc.topB_pos) hc.topB_lt hp
    (hs.mono fun _ h => h.1.top.1)
  have eC := roof_tail h.tends htr ho hk (i+5) 4
    (scaled_limit hl hC) (mul_pos hρ' hc.lowA_pos) hc.lowA_lt hf'
    (hs.mono fun _ h => h.1.bottom.2)
  have eD := roof_tail h.tends htr ho hk (i+4) 3
    (scaled_limit hl hD) (mul_pos hρ' hc.lowB_pos) hc.lowB_lt hr'
    (hs.mono fun _ h => h.1.bottom.1)
  have eM := roof_tail h.tends htr ho hk (i+3) 2
    ((tendsto_const_nhds (x := 4*density)).mul hmid) (mul_pos hρ' hc.middle_pos)
    hc.middle_lt hk' (hs.mono fun _ h => h.1.whole.1)
  filter_upwards [h.bad,htr,hs,hdT.eventually (eventually_gt_nhds hc.denT_pos),
    hdB.eventually (eventually_gt_nhds hc.denB_pos),hwid.eventually (eventually_gt_nhds hc.width_pos),
    hq.eventually (eventually_gt_nhds hc.quad_pos),hmid.eventually (eventually_gt_nhds hc.middle_pos),
    eA,eB,eC,eD,eM] with n hb hg hn' dT dB dW dQ dM h1 h2 h3 h4 h5
  have h₀ := direction_bound (p := p n) (r := r n) (i := i) (l := l n) hb
    hn'.1.whole.2 dT dB dW dQ dM
  have hb' : delta (K n) ≤ det (l n • w (M n) i) (p n-r n) := hn'.2
  have h₁ := mul_le_mul_of_nonneg_left (hb'.trans h₀) hρ'.le
  unfold loss cost
  linarith only [hg.area_bound,hb.small,h₁,h1,h2,h3,h4,h5]

end Nearby
end
end Pessimal.Near
