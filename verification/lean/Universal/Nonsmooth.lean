module

public import Universal.Rectangles
public import Packing.Strict

@[expose] public section

/- The two rectangles persist under compact approximation by strictly
convex bodies. We retain all four starts, so the determinant relation
can be passed to the limit before dividing by it. -/
namespace Pessimal
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {c z w p q : ℂ} {d : ℝ}

theorem Body.frontier_limit (hK : Body K)
    {L : ℕ → Set ℂ} {t : ℕ → ℝ} {x : ℕ → ℂ}
    (hL : ∀ n, Body (L n)) (hL' : ∀ n, L n ⊆ K)
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop (𝓝 1))
    (hm : ∀ n, MapsTo (fun y => c - t n • c + t n • y) K (L n))
    (hx : ∀ n, x n ∈ frontier (L n)) (hx' : Tendsto x atTop (𝓝 z)) :
    z ∈ frontier K := by
  refine ⟨subset_closure (hK.compact.isClosed.mem_of_tendsto hx'
      (.of_forall fun n => hL' n ((hL n).mem_of_frontier (hx n)))),?_⟩
  intro hi
  have hy : Tendsto (fun n => c + (t n)⁻¹ • (x n - c)) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((ht'.inv₀ one_ne_zero).smul (hx'.sub (tendsto_const_nhds (x := c))))
  obtain ⟨n,hn⟩ := (hy.eventually (eventually_mem_set.mpr (isOpen_interior.mem_nhds hi))).exists
  let f (y : ℂ) := c - t n • c + t n • y
  have ho : IsOpenMap f :=
    (isOpenMap_add_left _).comp (isOpenMap_smul₀ (ht n).ne')
  have hsub : f '' interior K ⊆ L n := by
    rintro _ ⟨a,ha,rfl⟩
    exact hm n (interior_subset ha)
  apply (hx n).2
  refine mem_interior.mpr ⟨_,hsub,ho _ isOpen_interior,_,hn,?_⟩
  unfold f
  rw [smul_add,smul_inv_smul₀ (ht n).ne']
  abel

private theorem choose_ratio :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ (∀ n, t n < 1) ∧ Tendsto t atTop (𝓝 1) := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictMono_tendsto (1:ℝ)
  refine ⟨fun n => max (1/2:ℝ) (u n),?_,?_,?_⟩
  · intro n
    exact lt_max_of_lt_left (by norm_num)
  · intro n
    exact max_lt (by norm_num) (hu n)
  · simpa only [max_eq_right (show (1/2:ℝ) ≤ 1 by norm_num)] using
      (tendsto_const_nhds (x := (1/2:ℝ))).max ht

private theorem rectangle_sequence (hK : Body K) (hc : c ∈ interior K)
    (hd : 0 < d) (hb : ChordBound K d) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    ∃ (L : Set ℂ) (z w p q r s : ℂ),
      Body L ∧ L ⊆ K ∧ MapsTo (fun y => c - t • c + t • y) K L ∧
      z ∈ sym K ∧ w ∈ sym K ∧ 0 < det z w ∧
      Seg (frontier L) z p ∧ Seg (frontier L) w q ∧
      Seg (frontier L) z r ∧ Seg (frontier L) w s ∧
      det z (r-p) = t^2*d ∧ det w (s-q) = t^2*d ∧
      det z w • (r-p) = (t^2*d) • w ∧ det z w • (s-q) = (t^2*d) • (-z) := by
  obtain ⟨L,hL,hs,hsub,hmap⟩ := hK.strict_approx hc ht ht'
  have hd' := mul_pos (pow_pos ht 2) hd
  have hb' : ChordBound L (t^2*d) :=
    hL.chordBound_iff.mpr ((mul_le_mul_of_nonneg_left (hK.chordBound_iff.mp hb)
      (sq_nonneg t)).trans (hK.delta_transfer hL ht hmap))
  obtain ⟨z,hz,w,hw,hm,p,q,hp,hr,hq,hv⟩ := hL.two_rectangles hs hd' hb'
  have hi : sym L ⊆ sym K := by
    rintro _ ⟨a,ha,b,hb,he⟩
    exact ⟨a,hsub ha,b,hsub hb,he⟩
  refine ⟨L,z,w,p,q,_,_,hL,hsub,hmap,hi hz,hi hw,hm,hp,hq,hr,hv,?_⟩
  rw [add_sub_cancel_left, sub_sub_cancel_left, ← smul_neg]
  have hdet (a b : ℂ) (r : ℝ) : det a (r • b) = r * det a b := by
    simp only [det, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hwz : det w (-z) = det z w := by
    simp only [det, Complex.neg_re, Complex.neg_im]
    ring
  rw [hdet, hdet, hwz, div_mul_cancel₀ _ hm.ne', smul_smul, smul_smul,
    mul_div_cancel₀ _ hm.ne']
  exact ⟨rfl,rfl,rfl,rfl⟩


private theorem rectangle_limit {u v a b : ℕ → ℂ} {D : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w))
    (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q))
    (hD : Tendsto D atTop (𝓝 d))
    (he : ∀ n, det (u n) (b n-a n) = D n)
    (hf : ∀ n, det (u n) (v n) • (b n-a n) = (D n) • (v n)) :
    det z (q-p) = d ∧ det z w • (q-p) = d • w := by
  constructor
  · exact tendsto_nhds_unique
      ((tendsto_det hu (hb.sub ha)).congr' (.of_forall he)) hD
  · exact tendsto_nhds_unique
      (((tendsto_det hu hv).smul (hb.sub ha)).congr' (.of_forall hf)) (hD.smul hv)

/-- Two rectangles for arbitrary plane convex bodies. The argument works
for every positive lower bound on the half-length parallelogram areas. -/
theorem Body.two_rectangles_general (hK : Body K) (hd : 0 < d) (hb : ChordBound K d) :
    ∃ z ∈ sym K, ∃ w ∈ sym K, 0 < det z w ∧
      ∃ p q, Seg (frontier K) z p ∧ Seg (frontier K) z (p + (d / det z w) • w) ∧
        Seg (frontier K) w q ∧ Seg (frontier K) w (q - (d / det z w) • z) := by
  obtain ⟨c,hc⟩ := hK.interior_nonempty
  obtain ⟨t,ht,ht',htlim⟩ := choose_ratio
  choose L z w p q r s h using fun n => rectangle_sequence hK hc hd hb (t n) (ht n) (ht' n)
  let G (n : ℕ) := ((z n,w n),(p n,q n),(r n,s n))
  have hg (n : ℕ) : G n ∈ (sym K ×ˢ sym K) ×ˢ (K ×ˢ K) ×ˢ K ×ˢ K := by
    obtain ⟨hL,hLK,_,hz,hw,_,hp,hq,hr,hs,_⟩ := h n
    exact ⟨⟨hz,hw⟩,⟨hLK (hL.mem_of_frontier hp.1),hLK (hL.mem_of_frontier hq.1)⟩,
      ⟨hLK (hL.mem_of_frontier hr.1),hLK (hL.mem_of_frontier hs.1)⟩⟩
  have hcc := hK.compact.prod hK.compact
  obtain ⟨⟨⟨u,v⟩,⟨a,b⟩,e,f⟩,⟨⟨hu,hv⟩,_⟩,φ,hφ,hlim⟩ :=
    ((hK.sym_compact.prod hK.sym_compact).prod (hcc.prod hcc)).tendsto_subseq hg
  have hu' : Tendsto (z ∘ φ) atTop (𝓝 u) := hlim.fst_nhds.fst_nhds
  have hv' : Tendsto (w ∘ φ) atTop (𝓝 v) := hlim.fst_nhds.snd_nhds
  have ha : Tendsto (p ∘ φ) atTop (𝓝 a) := hlim.snd_nhds.fst_nhds.fst_nhds
  have hb' : Tendsto (q ∘ φ) atTop (𝓝 b) := hlim.snd_nhds.fst_nhds.snd_nhds
  have he : Tendsto (r ∘ φ) atTop (𝓝 e) := hlim.snd_nhds.snd_nhds.fst_nhds
  have hf : Tendsto (s ∘ φ) atTop (𝓝 f) := hlim.snd_nhds.snd_nhds.snd_nhds
  have ht1 := htlim.comp hφ.tendsto_atTop
  have hdlim : Tendsto (fun n => (t (φ n))^2*d) atTop (𝓝 d) := by
    simpa only [Function.comp_apply,one_pow,one_mul] using (ht1.pow 2).mul_const d


  have hzw (x y : ℂ) : det y (-x) = det x y := by
    simp only [det,Complex.neg_re,Complex.neg_im]
    ring
  have hpair (n : ℕ) :
      Seg (frontier (L n)) (z n) (p n) ∧ Seg (frontier (L n)) (w n) (q n) ∧
      Seg (frontier (L n)) (z n) (r n) ∧ Seg (frontier (L n)) (w n) (s n) ∧
      det (z n) (r n-p n) = (t n)^2*d ∧ det (w n) (s n-q n) = (t n)^2*d ∧
      det (z n) (w n) • (r n-p n) = ((t n)^2*d) • w n ∧
      det (z n) (w n) • (s n-q n) = ((t n)^2*d) • (-(z n)) :=
    (h n).2.2.2.2.2.2
  obtain ⟨_,he'⟩ := rectangle_limit hu' hv' ha he hdlim
    (fun n => (hpair (φ n)).2.2.2.2.1) (fun n => (hpair (φ n)).2.2.2.2.2.2.1)
  obtain ⟨hdv,hf'⟩ := rectangle_limit hv' hu'.neg hb' hf hdlim
    (fun n => (hpair (φ n)).2.2.2.2.2.1) (fun n => by
      rw [hzw]
      exact (hpair (φ n)).2.2.2.2.2.2.2)
  rw [hzw] at hf'
  have hm : 0 < det u v := by
    have hl : 0 ≤ det u v :=
      ge_of_tendsto (tendsto_det hu' hv') (.of_forall fun n => (h (φ n)).2.2.2.2.2.1.le)
    refine lt_of_le_of_ne hl ?_
    intro h0
    rw [← h0,zero_smul] at he'
    have hv0 : v = 0 := (smul_eq_zero.mp he'.symm).resolve_left hd.ne'
    have hf0 : d = 0 := by simpa [hv0,det] using hdv.symm
    exact hd.ne' hf0
  have hseg {x y : ℕ → ℂ} {X Y : ℂ}
      (hx : Tendsto (x ∘ φ) atTop (𝓝 X)) (hy : Tendsto (y ∘ φ) atTop (𝓝 Y))
      (hs : ∀ n, Seg (frontier (L n)) (x n) (y n)) :
      Seg (frontier K) X Y := by
    have hg' {z' : ℕ → ℂ} {Z : ℂ} (hz : Tendsto z' atTop (𝓝 Z))
        (hf : ∀ n, z' n ∈ frontier (L (φ n))) : Z ∈ frontier K :=
      hK.frontier_limit (fun n => (h (φ n)).1) (fun n => (h (φ n)).2.1)
        (fun n => ht (φ n)) ht1 (fun n => (h (φ n)).2.2.1) hf hz
    exact ⟨hg' hy (fun n => (hs (φ n)).1), hg' (hy.add hx) (fun n => (hs (φ n)).2)⟩
  refine ⟨u,hu,v,hv,hm,a,b,hseg hu' ha (fun n => (hpair n).1),?_,
    hseg hv' hb' (fun n => (hpair n).2.1),?_⟩
  · have hh : a + (d/det u v) • v = e := by
      rw [div_eq_inv_mul, ← smul_smul, ← he', inv_smul_smul₀ hm.ne', add_sub_cancel]
    rw [hh]
    exact hseg hu' he (fun n => (hpair n).2.2.1)
  · have hh : b - (d/det u v) • u = f := by
      rw [sub_eq_add_neg, ← smul_neg, div_eq_inv_mul, ← smul_smul, ← hf',
        inv_smul_smul₀ hm.ne', add_sub_cancel]
    rw [hh]
    exact hseg hv' hf (fun n => (hpair n).2.2.2.1)

end
end Pessimal
