module

public import Example.Contacts
public import Example.Areas

@[expose] public section

/- Evaluate the actual directed-edge transfer used by the heptagon theorem.
   All five lengths are below the cutoff, so the face's third vertex
   has no effect on the transfer. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

variable {s : ℝ} {ω : Pt → ℝ}

theorem base_ne (s : ℝ) : origin ≠ toPt (V s) := by
  intro h
  have he := congrArg Pt.x h
  exact d_pos.ne (show 0 = d from he)

theorem within_clip (hs : |s| ≤ 15/100) : |s| ≤ v/2 :=
  hs.trans (by linarith [v_bounds.1])

theorem base_len (hs : |s| ≤ v/2) : len origin (toPt (V s)) < 192/100 := by
  apply (sq_lt_sq₀ (len_nonneg _ _) (by norm_num)).mp
  rw [len_sq,d2]
  simp only [origin,toPt,V,sub_zero]
  have h := pow_le_pow_left₀ (abs_nonneg s)
    (hs.trans (by linarith [v_bounds.2] : v/2 ≤ 22/100)) 2
  rw [sq_abs] at h
  linarith only [h,pow_le_pow_left₀ d_pos.le d_bounds.2.le 2]

theorem base_short (hs : |s| ≤ 15/100) : len origin (toPt (V s)) < cut :=
  (base_len (within_clip hs)).trans (by norm_num [cut])

/-- The normal at the second copy really is the chosen nearest normal. -/
theorem horizontal_choice (hs : |s| ≤ v/2) (ha : ω origin = t) (hb : ω (toPt (V s)) = t) :
    ∃ e, Picked (phaseA ω origin (toPt (V s))) (phaseB ω origin (toPt (V s))) ⟨true,0,e⟩ ∧
      len origin (toPt (V s)) * sin e = s := by
  let x := toPt (V s)
  obtain ⟨k,hk⟩ := reduce_angle (arg origin x) pi_pos
  let e := arg origin x + k*(2*π)
  have he : |e| ≤ π := hk
  have hx : d = len origin x * cos e := by
    unfold e
    rw [cos_add_int_mul_two_pi,← (arg_eq (base_ne s)).1]
    simp [toPt,V,origin]
  have hy : s = len origin x * sin e := by
    unfold e
    rw [sin_add_int_mul_two_pi,← (arg_eq (base_ne s)).2]
    simp [toPt,V,origin]
  have bound : |e| < t/2 := by
    by_contra! h
    have hc := cos_le_cos_of_nonneg_of_le_pi (half_pos t_pos).le he h
    rw [cos_abs,show t/2 = π/2-3*t by linarith [t_seven],cos_pi_div_two_sub] at hc
    have hl : len origin x ≤ 192/100 := (base_len hs).le
    have hu := mul_le_mul_of_nonneg_left (hc.trans sin3_interval.2) (len_nonneg origin x)
    linarith only [hu,hx,hl,d_bounds.1]
  refine ⟨e,⟨by norm_num,?_,?_,?_⟩,hy.symm⟩
  · refine ⟨-3,?_⟩
    simp only [phaseA,phaseB,ha,hb]
    push_cast
    linarith [t_seven]
  · change Same e (phaseB ω origin x)
    refine ⟨7*k-3,?_⟩
    unfold e phaseB x
    rw [hb]
    push_cast
    linarith only [t_seven,congrArg (fun r : ℝ => (k:ℝ)*r) t_seven]
  · simp only [mem_Icc,lo,hi]
    constructor <;> linarith [(abs_lt.mp bound).1,(abs_lt.mp bound).2]

/-- The base transfer stays linear all the way to the clipping
points, beyond the range used for the four-copy example. -/
theorem horizontal_flow (hs : |s| ≤ v/2) (ha : ω origin = t) (hb : ω (toPt (V s)) = t) :
    flow ω origin (toPt (V s)) = C*s := by
  obtain ⟨e,he,hy⟩ := horizontal_choice hs ha hb
  rw [flow,pair,(picked _ _).unique he _]
  change short true 0 (len origin (toPt (V s))*sin e) = _
  rw [hy]
  have h : |s/v| ≤ 1/2 := by
    rw [abs_div,abs_of_pos v_pos,div_le_iff₀ v_pos]
    linarith only [hs]
  have hc : clip (s/v) = s/v := by
    rw [clip,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  simp [short,w,τ,sg,hc]
  field_simp [v_pos.ne']

theorem horizontal_credit (hs : |s| ≤ 15/100) (ha : ω origin = t) (hb : ω (toPt (V s)) = t)
    (r : Pt) : credit ω origin (toPt (V s)) r = C*s := by
  rw [credit,transfer,ite_eq_left (base_short hs),horizontal_flow (within_clip hs) ha hb]

theorem reverse_credit (hs : |s| ≤ 15/100) (ha : ω origin = t) (hb : ω (toPt (V s)) = t)
    (r : Pt) : credit ω (toPt (V s)) origin r = -(C*s) := by
  have hl : len (toPt (V s)) origin < cut := by rw [len_symm]; exact base_short hs
  rw [credit,transfer,ite_eq_left hl,flow_reverse ω (base_ne s),horizontal_flow (within_clip hs) ha hb]

/-- By antisymmetry the transfer vanishes when the two phases agree. -/
theorem sloping_flow {x y : Pt} (hx : ω x = t) (hy : ω y = 0) :
    flow ω x y = 0 ∧ flow ω y x = 0 := by
  have h : Same (phaseA ω x y) (phaseB ω x y) :=
    ⟨-4,by rw [phaseA,phaseB,hx,hy]; push_cast; linarith [t_seven]⟩
  have k : Same (phaseA ω y x) (phaseB ω y x) :=
    ⟨-3,by rw [phaseA,phaseB,hx,hy]; push_cast; linarith [t_seven]⟩
  unfold flow
  exact ⟨by linarith only [pair_rev (len x y) h h.symm],
    by linarith only [pair_rev (len y x) k k.symm]⟩

theorem slope_short {a b : ℂ} {θ : ℝ} (hf : Face θ ((b-a)/2)) :
    len (toPt a) (toPt b) < cut := by
  have hn := norm_bound hf.mem
  rw [norm_div] at hn
  norm_num at hn
  rw [len,d2_complex,asC_toPt,asC_toPt,sqrt_sq (norm_nonneg _),cut]
  linarith

theorem slope_credit {a b : ℂ} {θ : ℝ} (hf : Face θ ((b-a)/2))
    (ha : ω (toPt a) = t) (hb : ω (toPt b) = 0) (r : Pt) :
    credit ω (toPt a) (toPt b) r = 0 ∧ credit ω (toPt b) (toPt a) r = 0 := by
  have hl := slope_short hf
  have hl' : len (toPt b) (toPt a) < cut := by rw [len_symm]; exact hl
  simp only [credit,transfer,ite_eq_left hl,ite_eq_left hl',(sloping_flow ha hb).1,
    (sloping_flow ha hb).2,and_self]

end
end Pessimal.Seven.Slide
