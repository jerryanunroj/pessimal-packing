module

public import Packing.Heptagon

@[expose] public section

/- The periodicity qualification in the rigidity theorem is essential.
Deleting any one copy from a double lattice leaves the same limiting area
fractions for every center function, and leaves no nonzero period. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory Filter Topology Metric

variable {K T : Set ℂ} {S : Set (Set ℂ)} {a b w : ℂ}

theorem Family.delete (h : Family K S) (T : Set ℂ) : Family K (S \ {T}) :=
  ⟨fun A ha => h.1 A ha.1,fun _ hx _ hy hxy => h.2 hx.1 hy.1 hxy⟩

theorem limit_delete {c : ℝ → ℂ} {d : ℝ}
    (h : Tendsto (fun R => fraction (⋃₀ S) (c R) R) atTop (𝓝 d)) (T : Set ℂ)
    (ht : IsCompact T) :
    Tendsto (fun R => fraction (⋃₀ (S \ {T})) (c R) R) atTop (𝓝 d) := by
  have he : Tendsto (fun R : ℝ => area T / (Real.pi * R^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop Real.pi_pos)
  have hl := h.sub he
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    let B := closedBall (c R) R
    let A := ⋃₀ (S \ {T})
    have hm : volume (A ∩ B) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_right (isCompact_closedBall ..).measure_ne_top
    have hi : (⋃₀ S) ∩ B ⊆ (A ∩ B) ∪ T := by
      rintro x ⟨⟨U,hu,hx⟩,hb⟩
      by_cases hu' : U = T
      · exact Or.inr (hu' ▸ hx)
      exact Or.inl ⟨⟨U,⟨hu,hu'⟩,hx⟩,hb⟩
    have hA : area ((⋃₀ S) ∩ B) ≤ area (A ∩ B) + area T :=
      (measureReal_mono hi (measure_union_ne_top hm ht.measure_ne_top)).trans
        (measureReal_union_le _ _)
    change area ((⋃₀ S) ∩ B) / area B - area T / (Real.pi * R^2) ≤ area (A ∩ B) / area B
    rw [show area B = _ from area_disk _ hr.le,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hA]) (by positivity)
  · filter_upwards with R
    apply div_le_div_of_nonneg_right _ measureReal_nonneg
    exact measureReal_mono (inter_subset_inter (sUnion_mono sdiff_subset) (Set.Subset.refl _))
      (measure_ne_top_of_subset inter_subset_right (isCompact_closedBall ..).measure_ne_top)

theorem Body.no_translation (hK : Body K) (he : Pessimal.translate a K = K) : a = 0 := by
  let f := fun z : ℂ => a.re*z.re + a.im*z.im
  obtain ⟨x,hx,hmax⟩ := hK.compact.exists_isMaxOn (hK.interior_nonempty.mono interior_subset)
    (show ContinuousOn f K by unfold f; fun_prop)
  have h : a+x ∈ K := he ▸ (show a+x ∈ Pessimal.translate a K from ⟨x,hx,rfl⟩)
  have hh : f (a+x) ≤ f x := hmax h
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [f,Complex.add_re,Complex.add_im] at hh
  linarith only [hh,sq_nonneg a.re,sq_nonneg a.im]

theorem IsPeriod.mem (ha : IsPeriod S a) (hT : T ∈ S) : translate a T ∈ S :=
  ha ▸ (mem_image_of_mem (translate a) hT)

private theorem period_range (K : Set ℂ) (a b w : ℂ) (n : ℤ × ℤ) :
    IsPeriod (range (doubleCopy K a b w)) (periodVec a b n) := by
  have he (r : Bool) (m : ℤ × ℤ) :
      translate (periodVec a b n) (doubleCopy K a b w (r,m)) =
        doubleCopy K a b w (r,n+m) := by
    simp only [doubleCopy,translate_comp,periodVec_add]
  ext U
  constructor
  · rintro ⟨_,⟨⟨r,m⟩,rfl⟩,rfl⟩
    exact ⟨_,(he r m).symm⟩
  · rintro ⟨⟨r,m⟩,rfl⟩
    exact ⟨_,⟨(r,m-n),rfl⟩,by rw [he,add_sub_cancel]⟩

private theorem period_color (hK : Body K) {u : ℂ} {r : Bool} {n m : ℤ × ℤ}
    (he : translate u (doubleCopy K a b w (r,n)) = doubleCopy K a b w (r,m)) :
    IsPeriod (range (doubleCopy K a b w)) u := by
  have hh : translate (periodVec a b (m-n)) (doubleCopy K a b w (r,n)) =
      doubleCopy K a b w (r,m) := by
    simp only [doubleCopy,translate_comp,periodVec_sub,sub_add_cancel]
  have h0 := congrArg (translate (-(periodVec a b (m-n)))) (he.trans hh.symm)
  rw [translate_comp,translate_comp,neg_add_cancel,translate_zero] at h0
  have ht := (hK.doubleCopy a b w (r,n)).no_translation h0
  rw [← neg_add_eq_zero.mp ht]
  exact period_range ..

private theorem period_delete {u : ℂ} (hT : T ∈ S) (hb : Body T)
    (h : IsPeriod S u) (hd : IsPeriod (S \ {T}) u) : u = 0 := by
  apply hb.no_translation
  by_contra he
  have hh := hd.neg.mem (show translate u T ∈ S \ {T} from ⟨h.mem hT,he⟩)
  rw [translate_comp,neg_add_cancel,translate_zero] at hh
  exact hh.2 rfl

theorem DoubleLattice.delete_free (h : DoubleLattice K S) (hK : Body K) (hT : T ∈ S)
    {u : ℂ} (hd : IsPeriod (S \ {T}) u) : u = 0 := by
  obtain ⟨a,b,w,hab,_,rfl⟩ := h
  obtain ⟨i,rfl⟩ := hT
  let T := doubleCopy K a b w i
  have hb : Body T := hK.doubleCopy ..
  have ht : T ∈ range (doubleCopy K a b w) := ⟨i,rfl⟩
  have ha : a ≠ 0 := fun he => hab (by simp [he,det])
  have hp : IsPeriod (range (doubleCopy K a b w)) a := by
    simpa [periodVec] using period_range K a b w (1,0)
  have hv : translate a T ∈ range (doubleCopy K a b w) \ {T} :=
    ⟨hp.mem ht,fun he => ha (hb.no_translation he)⟩
  have hv' := hd.mem hv
  have hv'' := hd.mem hv'
  obtain ⟨⟨f,n⟩,hf⟩ := hv.1
  obtain ⟨⟨g,m⟩,hg⟩ := hv'.1
  obtain ⟨⟨j,k⟩,hj⟩ := hv''.1
  by_cases hfg : f = g
  · subst g
    exact period_delete ht hb (period_color hK ((congrArg (translate u) hf).trans hg.symm)) hd
  by_cases hgj : g = j
  · subst j
    exact period_delete ht hb (period_color hK ((congrArg (translate u) hg).trans hj.symm)) hd
  have hfj : f = j := by cases f <;> cases g <;> cases j <;> simp_all only [ne_eq,not_true_eq_false]
  subst j
  have he : translate (u+u) (doubleCopy K a b w (f,n)) = doubleCopy K a b w (f,k) := by
    rw [hf,hj,← translate_comp]
  have h0 := period_delete ht hb (period_color hK he) (hd.add hd)
  exact add_self_eq_zero.mp h0

theorem Seven.single_deletion :
    Family H (articlePacking \ {H}) ∧
    (∀ c, densityOf (articlePacking \ {H}) c = Heptagon.density) ∧
    (∀ u, IsPeriod (articlePacking \ {H}) u → u = 0) := by
  have hH : H ∈ articlePacking := ⟨(false,0),by simp [doubleCopy]⟩
  exact ⟨article_double.family.delete _,fun c => (limit_delete (article_limit c) H H_body.compact).limsup_eq,
    fun _ h => article_double.delete_free H_body hH h⟩

end
end Pessimal
