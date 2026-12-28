module

public import Packing.GridReduce

@[expose] public section

/- A contact of the difference grid is primitive. Parallel half-length
chords then cannot extend across more than one intervening grid line. -/
namespace Pessimal.Grid
noncomputable section
open Set Filter Topology Metric

variable {K : Set ℂ} {a b w z v : ℂ} {n : Index}

private theorem primitive (h : Good K a b w) (hK : Body K) (hn : n ≠ 0)
    (hz : periodVec a b n ∈ sym K) : Int.gcd n.1 n.2 = 1 := by
  let g := Int.gcd n.1 n.2
  have hg : g ≠ 0 := by
    intro he
    exact hn (Prod.ext (Int.gcd_eq_zero_iff.mp he).1 (Int.gcd_eq_zero_iff.mp he).2)
  by_contra h1
  change g ≠ 1 at h1
  have hgt : 1 < (g:ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hg0 : 0 < (g:ℝ) := zero_lt_one.trans hgt
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left n.1 n.2
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right n.1 n.2
  change n.1 = (g:ℤ)*x at hx
  change n.2 = (g:ℤ)*y at hy
  have hn' : (x,y) ≠ (0 : Index) := by
    intro he
    have hx0 : x = 0 := congrArg Prod.fst he
    have hy0 : y = 0 := congrArg Prod.snd he
    exact hn (Prod.ext (hx.trans (by simp [hx0])) (hy.trans (by simp [hy0])))
  apply h.same (x,y) hn'
  have he : periodVec a b n = (g:ℝ) • periodVec a b (x,y) := by
    simp only [periodVec,hx,hy,Int.cast_mul,Int.cast_natCast,mul_smul,smul_add]
  have hi := hK.sym_convex.combo_interior_self_mem_interior hK.zero_mem_interior_sym hz
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)) (inv_pos.mpr hg0).le (by ring)
  rwa [he,smul_zero,zero_add,inv_smul_smul₀ hg0.ne'] at hi

theorem Good.mate (h : Good K a b w) (hK : Body K) (hn : n ≠ 0)
    (hz : periodVec a b n ∈ sym K) :
    ∃ m : Index, det (periodVec a b n) (periodVec a b m) = |det a b| := by
  let m : Index := (-Int.gcdB n.1 n.2,Int.gcdA n.1 n.2)
  have e : (1:ℤ) = n.1*m.2-n.2*m.1 := by
    simpa [m,primitive h hK hn hz] using Int.gcd_eq_gcd_ab n.1 n.2
  have e' : (1:ℝ) = n.1*(m.2:ℝ)-n.2*(m.1:ℝ) := by exact_mod_cast e
  have hdet : det (periodVec a b n) (periodVec a b m) = det a b := by
    have he := congrArg (fun t => t*det a b) e'
    simp only [det,periodVec,Complex.smul_re,Complex.smul_im,Complex.add_re,
      Complex.add_im,smul_eq_mul] at he ⊢
    linarith only [he]
  rcases le_total 0 (det a b) with hp|hm
  · exact ⟨m,hdet.trans (abs_of_nonneg hp).symm⟩
  · refine ⟨-m,?_⟩
    rw [abs_of_nonpos hm,← hdet]
    simp only [det,periodVec,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_smul,Complex.add_re,
      Complex.add_im,Complex.neg_re,Complex.neg_im]
    ring

private theorem vertical (hd : det z v ≠ 0) (x : ℂ) :
    det z x = det z v * (coords hd x).im := by
  have hh (u : ℂ) : det z (columns z v u) = det z v * u.im := by
    simp [columns,det]; ring
  simpa only [columns_coords] using hh (coords hd x)

private theorem crosses (hd : det z v ≠ 0) (hK : Body K) (r : ℂ)
    (hr : Seg (interior K) z r) (k : ℤ) (hk : (coords hd (r-w)).im = (k:ℝ)) :
    ∃ i : Index, w + periodVec z v i ∈ interior K := by
  let x := (coords hd (r-w)).re
  let m := ⌈x⌉
  let u : ℝ := m-x
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.le_ceil _)
  have hu' : u ≤ 1 := by unfold u m; linarith [Int.ceil_lt_add_one x]
  have he : x • z + (k:ℝ) • v = r-w := by
    simpa only [columns_apply,hk,x] using columns_coords hd (r-w)
  refine ⟨(m,k),?_⟩
  have he' : w + periodVec z v (m,k) = (1-u) • r + u • (r+z) := by
    have hh : r = w + (x • z + (k:ℝ) • v) := by rw [he]; abel
    rw [smul_add,sub_smul,one_smul]
    simp only [periodVec,hh,u,sub_smul]
    abel
  rw [he']
  exact hK.convex.interior hr.1 hr.2 (sub_nonneg.mpr hu') hu (by ring)

private theorem one_step (hd : 0 < det z v) (hK : Body K)
    (hx : ∀ i : Index, w + periodVec z v i ∉ interior K)
    {p q : ℂ} (hp : Seg (interior K) z p) (hq : Seg (interior K) z q) :
    det z (p-q) ≤ det z v := by
  by_contra! h
  let Y := fun r => (coords hd.ne' (r-w)).im
  have hh : 1 < Y p-Y q := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [mul_one,mul_sub,show det z v * Y p = det z (p-w) from (vertical hd.ne' _).symm,
      show det z v * Y q = det z (q-w) from (vertical hd.ne' _).symm]
    simp only [det,Complex.sub_re,Complex.sub_im] at h ⊢
    linarith only [h]
  let k := ⌈Y q⌉
  have h1 : Y q ≤ k := Int.le_ceil _
  have h2 : (k:ℝ) < Y p := by unfold k; linarith only [hh,Int.ceil_lt_add_one (Y q)]
  have hdif : 0 < Y p-Y q := zero_lt_one.trans hh
  let t := ((k:ℝ)-Y q)/(Y p-Y q)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hdif.le
  have ht' : t ≤ 1 := (div_le_one hdif).mpr (by linarith only [h2])
  let r := t • p + (1-t) • q
  have hr : Seg (interior K) z r := by
    refine ⟨hK.convex.interior hp.1 hq.1 ht (sub_nonneg.mpr ht') (by ring),?_⟩
    rw [show r+z = t • (p+z) + (1-t) • (q+z) by
      unfold r; rw [smul_add,smul_add,sub_smul,sub_smul,one_smul,one_smul]; abel]
    exact hK.convex.interior hp.2 hq.2 ht (sub_nonneg.mpr ht') (by ring)
  have hk : Y r = k := by
    have er : r-w = t • (p-w) + (1-t) • (q-w) := by
      unfold r; rw [smul_sub,smul_sub,sub_smul,sub_smul,one_smul,one_smul]; abel
    have hY : Y r = t*Y p+(1-t)*Y q := by
      unfold Y
      rw [er,map_add,map_smul,map_smul,Complex.add_im,Complex.smul_im,Complex.smul_im]
      rfl
    rw [hY]
    have hh' : t * (Y p-Y q) = (k:ℝ)-Y q := div_mul_cancel₀ _ hdif.ne'
    linarith only [hh']
  obtain ⟨i,hi⟩ := crosses hd.ne' hK r hr k hk
  exact hx i hi

theorem Good.contact (h : Good K a b w) (hK : Body K) (hn : n ≠ 0)
    (hz : periodVec a b n ∈ sym K) : delta K ≤ |det a b| := by
  obtain ⟨m,hm⟩ := h.mate hK hn hz
  have hd : 0 < det (periodVec a b n) (periodVec a b m) := hm.symm ▸ abs_pos.mpr h.rank
  have hx := h.change n m 0 hd.ne'
  rw [periodVec_zero,add_zero] at hx
  by_contra! hbad
  have hf := hK.delta_le_F (show periodVec a b n ∈ frontier (sym K) from
    ⟨subset_closure hz,h.same n hn⟩)
  obtain ⟨p,q,hp,hq,he⟩ := hK.exists_interior_det_gt hz (hbad.trans_le hf)
  exact he.not_ge ((one_step hd hK hx.cross hp hq).trans_eq hm)

end
end Pessimal.Grid
