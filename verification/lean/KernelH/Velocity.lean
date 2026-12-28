module

public import KernelH.Switch

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real Filter Topology

theorem small_positive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s :=
  eventually_mem_nhdsWithin

theorem strict_event {f g : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (h : f 0 < g 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s < g s :=
  (hf.eventually_lt hg h).filter_mono nhdsWithin_le_nhds

private theorem affine_event {x y : ℝ} (hx : 0 ≤ x) (hy : x = 0 → 0 ≤ y) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ x+s*y := by
  rcases hx.eq_or_lt with he|hl
  · exact small_positive.mono fun _ hs => add_nonneg hx (mul_nonneg hs.le (hy he.symm))
  exact (strict_event (f:=fun _ => 0) (g:=fun s => x+s*y)
    (by fun_prop) (by fun_prop) (by simpa using hl)).mono fun _ h => h.le

namespace Beam
variable {f : Beam} {A B : ℝ} {E V : Vec}

private theorem stay_short (e : f.Fits E) (hl : mag E < cut ∨ dot E V < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), dot (E+s • V) (E+s • V) ≤ cut^2 := by
  rcases hl with ht|ht
  · have hh : dot E E < cut^2 := by
      rw [← mag_sq]
      exact pow_lt_pow_left₀ ht (mag_nonneg _) (by norm_num)
    exact (strict_event (f:=fun s => dot (E+s • V) (E+s • V)) (g:=fun _ => cut^2)
      (by unfold dot; fun_prop) (by fun_prop) (by simpa using hh)).mono fun _ h => h.le
  have ev := strict_event (f:=fun s => 2*dot E V+s*dot V V) (g:=fun _ => 0)
    (by fun_prop) (by fun_prop) (by simp; linarith)
  filter_upwards [ev,small_positive] with s h hs
  simp only [dot_add,add_dot,dot_smul,smul_dot,dot_symm V E]
  linarith only [e.short,mul_neg_of_pos_of_neg hs h]

theorem Enter.stay (h : f.Enter E V) (e : f.Fits E)
    (ha : height f.z < f.a E ∨ f.a V = 0)
    (hl : mag E < cut ∨ dot E V < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.Fits (E+s • V) := by
  have h₁ := affine_event (sub_nonneg.mpr e.normal)
    (y:=f.a V) (by intro he; rcases ha with ha|ha <;> linarith)
  have h₂ := affine_event e.lower h.lower
  have h₃ := affine_event (neg_nonneg.mpr e.upper)
    (y:=-f.right V) (by intro he; exact neg_nonneg.mpr (h.upper (neg_eq_zero.mp he)))
  filter_upwards [stay_short e hl,h₁,h₂,h₃] with s hs hn hl hu
  refine ⟨?_,?_,?_,hs⟩
  · simp only [a,dot_add,dot_smul] at hn ⊢
    linarith only [hn]
  · simp only [left,blade,a,y,dot_add,dot_smul,cross_add,cross_smul] at hl ⊢
    linarith only [hl]
  · simp only [right,blade,a,y,dot_add,dot_smul,cross_add,cross_smul] at hu ⊢
    linarith only [hu]

/-- A one-sided affine credit estimate. At a corner of the clipped
    function one may take the more expensive of the two slopes. -/
theorem variation (h : f.Source A B) (E V : Vec) :
    ∃ k : ℝ, f.Active E k ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      f.credit (E+s • V) ≤ f.credit E + s*k*f.y V := by
  let x := τ f.g f.z (f.y E)
  let y := sg f.g*f.y V/v
  let W := C*v*w f.z
  have hW : 0 ≤ W := mul_nonneg (mul_pos C_pos v_pos).le (w_mem h.z_unit).1
  have update (s : ℝ) : f.credit (E+s • V) = W*(clip (x+s*y)-f.z/4) := by
    simp only [credit,short,τ,Beam.y,cross_add,cross_smul,W,x,y]
    congr 3
    ring
  have init : f.credit E = W*(clip x-f.z/4) := rfl
  rcases lt_or_ge x (-(1/2)) with low|low
  · refine ⟨0,.inl rfl,?_⟩
    have ev := strict_event (f:=fun s => x+s*y) (g:=fun _ => -(1/2))
      (by fun_prop) (by fun_prop) (by simpa using low)
    filter_upwards [ev] with s hs
    simp only [update,init,clip,max_eq_left (le_trans (min_le_left x (1/2)) low.le),
      max_eq_left (le_trans (min_le_left (x+s*y) (1/2)) hs.le),mul_zero,zero_mul,add_zero,le_refl]
  rcases lt_or_ge (1/2) x with high|high
  · refine ⟨0,.inl rfl,Eventually.of_forall fun s => ?_⟩
    rw [update,init,mul_zero,zero_mul,add_zero]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) hW
    have hclip : clip x = 1/2 := by unfold clip; rw [min_eq_right high.le,max_eq_right (by norm_num)]
    exact (abs_le.mp (clip_bounds _)).2.trans_eq hclip.symm
  have hclip : clip x = x := by rw [clip,min_eq_left high,max_eq_right low]
  rcases le_total y 0 with hy|hy
  · refine ⟨0,.inl rfl,?_⟩
    filter_upwards [small_positive] with s hs
    rw [update,init,hclip,mul_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (max_le low ((min_le_left _ _).trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hs.le hy)))) _) hW
  · refine ⟨C*sg f.g*w f.z,.inr ⟨rfl,abs_le.mpr ⟨low,high⟩⟩,?_⟩
    filter_upwards [small_positive] with s hs
    rw [update,init,hclip]
    calc
      _ ≤ W*((x+s*y)-f.z/4) := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (max_le (low.trans (le_add_of_nonneg_right (mul_nonneg hs.le hy)))
          (min_le_left _ _)) _) hW
      _ = _ := by
        have hv := v_pos
        unfold W y
        field_simp
        ring

end Beam
end
end Heptagon.ShortEdge
