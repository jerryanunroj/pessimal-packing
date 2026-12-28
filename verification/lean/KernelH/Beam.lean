module

public import KernelH.Vector

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real Set

def mag (E : Vec) := √(dot E E)
theorem mag_sq (E : Vec) : mag E^2 = dot E E := Real.sq_sqrt (square_nonneg E)
theorem mag_nonneg (E : Vec) : 0 ≤ mag E := Real.sqrt_nonneg _
theorem mag_vec (p q : Pt) : mag (vec p q) = len p q := by
  rw [mag,vec_len,Real.sqrt_sq (len_nonneg _ _)]

/-- One fixed orientation phase and one of the finitely many separating
    normals. The closed angular interval is expressed by two linear
    inequalities on the edge vector. -/
structure Beam where
  g : Bool
  z : ℝ
  N : Vec

namespace Beam
def a (f : Beam) (E : Vec) := dot f.N E
def y (f : Beam) (E : Vec) := cross f.N E
def credit (f : Beam) (E : Vec) := short f.g f.z (f.y E)
def blade (f : Beam) (x : ℝ) (E : Vec) := cos x*f.y E - sin x*f.a E
def left (f : Beam) (E : Vec) := f.blade (lo f.g f.z) E
def right (f : Beam) (E : Vec) := f.blade (hi f.g f.z) E
def eps (f : Beam) (E : Vec) := arctan (f.y E/f.a E)
def off (f : Beam) (E : Vec) := f.eps E/t-sg f.g*f.z/2

structure Source (f : Beam) (A B : ℝ) : Prop where
  z_unit : |f.z| ≤ 1
  phase : Same (t*f.z) (A-B)
  normal : ∃ n : ℝ, f.N = dir n ∧ Same n (if f.g then B+π else A)

structure Fits (f : Beam) (E : Vec) : Prop where
  normal : height f.z ≤ f.a E
  lower : 0 ≤ f.left E
  upper : f.right E ≤ 0
  short : dot E E ≤ cut^2

variable {A B : ℝ} {f : Beam} {E : Vec}

theorem Source.unit (h : f.Source A B) : dot f.N f.N = 1 := by
  obtain ⟨n,hn,_⟩ := h.normal
  rw [hn,dir_unit]

theorem source_finite (A B z : ℝ) : {f : Beam | f.Source A B ∧ f.z = z}.Finite := by
  let ax (b : Bool) := if b then B+π else A
  let beam (p : Bool × Fin 7) : Beam := ⟨p.1,z,dir (ax p.1+p.2.val*(2*t))⟩
  apply (Set.finite_range beam).subset
  rintro ⟨g,z',N⟩ ⟨h,hz⟩
  change z' = z at hz
  subst z'
  obtain ⟨n,hn,k,hk⟩ := h.normal
  let i : Fin 7 := ⟨(k%7).toNat,by omega⟩
  have he : k = (i.val:ℤ)+7*(k/7) := by
    dsimp only [i]
    omega
  have hn' : n = (ax g+(i.val:ℝ)*(2*t))+(k/7:ℤ)*(2*π) := by
    change n = ax g+k*(2*t) at hk
    have hc : (k:ℝ) = (i.val:ℝ)+7*((k/7:ℤ):ℝ) := by exact_mod_cast he
    rw [hk,← t_seven]
    nth_rw 1 [hc]
    ring
  change N = dir n at hn
  refine ⟨(g,i),?_⟩
  rw [hn,hn']
  simp [beam,dir]

theorem component (h : f.Source A B) (E : Vec) : f.a E^2 + f.y E^2 = dot E E := by
  rw [a,y,square_expand,h.unit,one_mul]

theorem lower_bound (h : f.Source A B) (e : f.Fits E) : m ≤ f.a E :=
  (height_lower h.z_unit).trans e.normal

theorem a_pos (h : f.Source A B) (e : f.Fits E) : 0 < f.a E :=
  lt_of_lt_of_le (by linarith [m_lo]) (lower_bound h e)

theorem a_le (h : f.Source A B) (E : Vec) : f.a E ≤ mag E := by
  exact le_of_sq_le_sq (by linarith [component h E,mag_sq E,sq_nonneg (f.y E)]) (mag_nonneg E)

theorem lengths (h : f.Source A B) (e : f.Fits E) : m ≤ mag E ∧ mag E ≤ cut := by
  refine ⟨(lower_bound h e).trans (a_le h E),?_⟩
  exact le_of_sq_le_sq ((mag_sq E).trans_le e.short) (by norm_num [cut])

theorem mag_pos (h : f.Source A B) (e : f.Fits E) : 0 < mag E :=
  (a_pos h e).trans_le (a_le h E)

theorem cap_bound (h : f.Source A B) (e : f.Fits E) : |f.credit E| ≤ cap (mag E) :=
  short_cap h.z_unit e.normal ((mag_sq E).trans (component h E).symm)

theorem coords (h : f.Source A B) (e : f.Fits E) :
    f.a E = mag E*cos (f.eps E) ∧ f.y E = mag E*sin (f.eps E) := by
  have hc : 0 < cos (f.eps E) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have ha := a_pos h e
  have hm := mag_pos h e
  have ht : tan (f.eps E) = f.y E/f.a E := tan_arctan _
  rw [tan_eq_sin_div_cos,div_eq_div_iff hc.ne' ha.ne'] at ht
  have eq : f.a E = mag E*cos (f.eps E) := by
    apply (sq_eq_sq₀ ha.le (mul_pos hm hc).le).mp
    rw [mul_pow,mag_sq,← component h]
    have h₁ := congrArg (fun x => x^2) ht
    have h₂ := congrArg (fun x => f.a E^2*x) (sin_sq_add_cos_sq (f.eps E))
    linarith only [h₁,h₂]
  refine ⟨eq,mul_right_cancel₀ hc.ne' ?_⟩
  rw [eq] at ht
  linarith only [ht]

theorem blade_eq (h : f.Source A B) (e : f.Fits E) (x : ℝ) :
    f.blade x E = mag E*sin (f.eps E-x) := by
  obtain ⟨hc,hs⟩ := coords h e
  rw [blade,hc,hs,sin_sub]
  ring

theorem offset (h : f.Source A B) (e : f.Fits E) :
    f.eps E ∈ Icc (lo f.g f.z) (hi f.g f.z) := by
  obtain ⟨hl,_,_,hu⟩ := cone_size f.g h.z_unit
  have hlow : -(π/2) < f.eps E := neg_pi_div_two_lt_arctan _
  have hupp : f.eps E < π/2 := arctan_lt_pi_div_two _
  have hm := mag_pos h e
  have lower := e.lower
  have upper := e.upper
  rw [left,blade_eq h e] at lower
  rw [right,blade_eq h e] at upper
  constructor
  · by_contra! hn
    have hs := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hn) (by linarith [t_seven,t_pos,
      (cone_size f.g h.z_unit).2.1])
    exact lower.not_gt (mul_neg_of_pos_of_neg hm hs)
  · by_contra! hn
    have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hn) (by linarith
      [(cone_size f.g h.z_unit).2.2.1,pi_pos])
    exact upper.not_gt (mul_pos hm hs)

theorem eps_bound (h : f.Source A B) (e : f.Fits E) : |f.eps E| ≤ t := by
  have hm := offset h e
  have hc := cone_size f.g h.z_unit
  exact abs_le.mpr ⟨hc.1.trans hm.1,hm.2.trans hc.2.2.2⟩

theorem eps_lift (h : f.Source A B) (e : f.Fits E) {n : ℝ} (hn : f.N = dir n) :
    E = mag E • dir (n+f.eps E) := by
  have he := resolve f.N E h.unit
  change E = f.a E • f.N + f.y E • perp f.N at he
  obtain ⟨hc,hs⟩ := coords h e
  rw [hc,hs,hn] at he
  rw [dir_add,smul_add,smul_smul,smul_smul]
  exact he

theorem off_bound (h : f.Source A B) (e : f.Fits E) : |f.off E| ≤ 1/2 := by
  have ho := offset h e
  simp only [mem_Icc,lo,hi] at ho
  rw [off,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ t_pos <;>
    rw [sub_mul,div_mul_cancel₀ _ t_pos.ne'] <;> linarith

theorem touch_small (h : f.Source A B) (e : f.Fits E) (he : f.a E = height f.z) :
    mag E ≤ 2 := by
  let r := t*(1+|f.z|)/2
  have hg : |sg f.g*f.z| = |f.z| := by rw [abs_mul,abs_sg,one_mul]
  have hm := abs_le.mp hg.le
  have ho := offset h e
  simp only [mem_Icc,lo,hi] at ho
  have hl : |f.eps E| ≤ r := by
    unfold r
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hm.1 t_pos.le,
      mul_le_mul_of_nonneg_left hm.2 t_pos.le]
  have hu : r ≤ t := by
    unfold r
    linarith [mul_le_mul_of_nonneg_left h.z_unit t_pos.le]
  have hp := cos_pos_of_mem_Ioo (x:=r)
    ⟨by linarith [abs_nonneg (f.eps E),pi_pos],by linarith [t_seven,t_pos]⟩
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [t_seven,t_pos]) hl
  rw [cos_abs] at hc
  have hi : height f.z = 2*cos r*cos (t-r) := by
    rw [height_eq,hfun,w,sub_sub_cancel]
    have hh : t*|f.z| = r-(t-r) := by unfold r; ring
    rw [hh,cos_sub,show u = cos (r+(t-r)) by rw [add_sub_cancel]; rfl,cos_add]
    ring
  have ha := (coords h e).1
  rw [he,hi] at ha
  apply le_of_mul_le_mul_right _ hp
  linarith only [ha,mul_le_mul_of_nonneg_left hc (mag_nonneg E),
    mul_le_mul_of_nonneg_left (cos_le_one (t-r)) hp.le]

/-- A chosen pair yields a feasible beam with exactly the edge credit. -/
theorem exists_beam {ω : Pt → ℝ} {p q : Pt} (hne : p ≠ q) (hs : Nonoverlap ω p q)
    (hl : len p q ≤ cut) :
    ∃ f : Beam, f.Source (ω p) (ω q) ∧ f.Fits (vec p q) ∧ f.credit (vec p q) = flow ω p q := by
  let s := chosen (phaseA ω p q) (phaseB ω p q)
  have h : Picked (phaseA ω p q) (phaseB ω p q) s := picked _ _
  let n := arg p q-s.e
  let f : Beam := ⟨s.g,s.z,dir n⟩
  have hp : f.Source (ω p) (ω q) := by
    refine ⟨h.unit,?_,n,rfl,?_⟩
    · obtain ⟨k,hk⟩ := h.phase
      unfold phaseA phaseB at hk
      exact ⟨k+3,by simp only [f]; push_cast; linarith [t_seven]⟩
    have hn := h.normal
    simp only [f,phaseA,phaseB] at hn ⊢
    split
    next he =>
      rw [ite_eq_left he] at hn
      obtain ⟨k,hk⟩ := hn
      exact ⟨-k-7,by unfold n; push_cast; linarith [t_seven]⟩
    next he =>
      rw [ite_eq_right he] at hn
      obtain ⟨k,hk⟩ := hn
      exact ⟨-k,by unfold n; push_cast; linarith⟩
  have he : arg p q - n = s.e := by unfold n; ring
  have hx : f.a (vec p q) = len p q*cos s.e := by
    rw [a,vec_arg hne,dot_smul,show f.N = dir n from rfl,dot_dir,he]
  have hy : f.y (vec p q) = len p q*sin s.e := by
    rw [y,vec_arg hne,cross_smul,show f.N = dir n from rfl,cross_dir,he]
  have hr (x : ℝ) : f.blade x (vec p q) = len p q*sin (s.e-x) := by
    rw [blade,hx,hy,sin_sub]
    ring
  refine ⟨f,hp,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [hx]
    exact h.support (hs.along hne)
  · rw [left,hr]
    have ho := h.offset
    apply mul_nonneg (len_nonneg p q)
    apply sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ho.1)
    change s.e-lo s.g s.z ≤ π
    linarith [ho.2,width s.g s.z,t_pos,t_seven]
  · rw [right,hr]
    have ho := h.offset
    apply mul_nonpos_of_nonneg_of_nonpos (len_nonneg p q)
    apply sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr ho.2)
    change -π ≤ s.e-hi s.g s.z
    linarith [ho.1,width s.g s.z,t_pos,t_seven]
  · rw [vec_len]
    exact pow_le_pow_left₀ (len_nonneg _ _) hl 2
  · rw [credit,hy]; rfl

end Beam
end
end Heptagon.ShortEdge
