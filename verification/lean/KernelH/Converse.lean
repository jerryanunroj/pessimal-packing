module

public import KernelH.Marked
public import KernelH.Vector
public import Heptagon.Lattice

@[expose] public section

/- The converse equality statement. In any labeling of the marked
   model all three transfers vanish and the area is exactly critical. -/
namespace Heptagon.ShortEdge
noncomputable section
open Real

variable {ω : Pt → ℝ} {p q r : Pt} {θ : ℝ}

private theorem opposite_zero (h : Same (ω p) (ω q+t)) : flow ω p q = 0 := by
  let s := chosen (phaseA ω p q) (phaseB ω p q)
  have hs : Picked (phaseA ω p q) (phaseB ω p q) s := picked _ _
  obtain ⟨i,hi⟩ := hs.phase
  obtain ⟨j,hj⟩ := h
  unfold phaseA phaseB at hi
  have eq : s.z = 2*((i+j+4:ℤ):ℝ)-1 := by
    apply mul_left_cancel₀ t_pos.ne'
    push_cast
    linarith [t_seven]
  have h₁ := abs_le.mp hs.unit
  have hc : (i+j+4:ℤ) = 0 ∨ (i+j+4:ℤ) = 1 := by
    have h₂ : (0:ℝ) ≤ ((i+j+4:ℤ):ℝ) := by linarith
    have h₃ : ((i+j+4:ℤ):ℝ) ≤ 1 := by linarith
    have h₄ : 0 ≤ i+j+4 := by exact_mod_cast h₂
    have h₅ : i+j+4 ≤ 1 := by exact_mod_cast h₃
    omega
  change s.loss (len p q) = 0
  rcases hc with e|e <;> norm_num [Choice.loss,short,w,eq,e]

private theorem base_angle (hne : p ≠ q) (hl : len p q = d) (v : vec p q = d • dir θ) :
    Same (arg p q) θ := by
  have e : cos (arg p q-θ) = 1 := by
    have hh := vec_arg hne
    rw [hl,v] at hh
    have he := congrArg (dot (dir θ)) hh
    rw [dot_smul,dot_smul,dir_unit,dot_dir] at he
    exact (mul_left_cancel₀ d_pos.ne' he).symm
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp e
  refine ⟨7*k,?_⟩
  push_cast
  linarith [congrArg (fun z : ℝ => (k:ℝ)*z) t_seven]

private theorem base_zero (ha : Same (arg p q) θ) (hp : Same (ω p) (θ+t))
    (hq : Same (ω q) (θ+t)) : flow ω p q = 0 := by
  have sa : Same (-t) (phaseA ω p q) := by
    rw [show -t = θ-(θ+t) by ring]
    exact (ha.sub hp).symm
  have sb : Same 0 (phaseB ω p q) := by
    refine Same.trans ?_ (((ha.add (Same.refl π)).sub hq).symm)
    exact ⟨-3,by push_cast; linarith [t_seven]⟩
  have hc : Picked (-t) 0 ⟨true,0,0⟩ := by
    refine ⟨by norm_num,by simpa using Same.refl t,Same.refl _,?_⟩
    simp only [Set.mem_Icc,lo,hi]
    constructor <;> linarith [t_pos]
  rw [flow,pair,(picked _ _).unique (hc.lift sa sb) _]
  norm_num [Choice.loss,short,τ,clip]

private theorem edge_coords (h : Marked ω p q r) :
    ∃ θ : ℝ, Same (ω p) (θ+t) ∧ Same (ω q) (θ+t) ∧ Same (ω r) θ ∧
    vec p q = d • dir θ ∧ ∃ y : ℝ, |y| = Y ∧ vec p r = X • dir θ + y • perp (dir θ) := by
  obtain ⟨θ,hp,hq,hr,h₁,h₂,h₃⟩ := h
  refine ⟨θ,hp,hq,hr,?_,?_⟩
  · exact Prod.ext h₁ h₂
  rcases h₃ with ⟨hx,hy⟩|⟨hx,hy⟩
  · refine ⟨Y,abs_of_pos Y_pos,?_⟩
    ext <;> simp [vec,dir,perp,hx,hy,sub_eq_add_neg]
  · refine ⟨-Y,by rw [abs_neg,abs_of_pos Y_pos],?_⟩
    ext <;> simp [vec,dir,perp,hx,hy,sub_eq_add_neg]

theorem Marked.metrics (h : Marked ω p q r) :
    len p q = d ∧ len q r ^ 2 = (X-d)^2+Y^2 ∧ len r p ^ 2 = X^2+Y^2 ∧
      |turn p q r| = d*Y := by
  obtain ⟨θ,_,_,_,v,y,hy,w⟩ := edge_coords h
  have y₂ : y^2 = Y^2 := by rw [← hy,sq_abs]
  have u : vec q r = (X-d) • dir θ + y • perp (dir θ) := by
    rw [sub_smul,show vec q r = vec p r-vec p q by ext <;> simp [vec],v,w]
    abel
  have hh (z : ℝ) : dot (z • dir θ+y • perp (dir θ)) (z • dir θ+y • perp (dir θ)) =
      z^2+Y^2 := by
    simp [sq,← y₂]
  refine ⟨?_,?_,?_,?_⟩
  · apply (sq_eq_sq₀ (len_nonneg _ _) d_pos.le).mp
    rw [← vec_len,v,smul_dot,dot_smul,dir_unit]
    ring
  · rw [← vec_len,u,hh]
  · rw [len_symm,← vec_len,w,hh]
  · rw [← vec_turn,v,u]
    simp [abs_mul,abs_of_pos d_pos,hy,mul_comm]

private theorem side_squares :
    (X-d)^2+Y^2 = -17*u^2+7*u/2+14 ∧ X^2+Y^2 = -29*u^2+8*u+20 := by
  unfold X Y d
  rw [mul_pow,v_sq]
  constructor
  · linarith only [congrArg (fun z => (-25*u^3/2-15*u^2/4+35*u/2+21/16)*z) u_cubic]
  · linarith only [congrArg (fun z => (-25*u^3/2-15*u^2/4+35*u/2-3/16)*z) u_cubic]

theorem Marked.lengths (h : Marked ω p q r) :
    (19009/10000 < len p q ∧ len p q < 19010/10000) ∧
    (18313/10000 < len q r ∧ len q r < 18314/10000) ∧
    (19149/10000 < len r p ∧ len r p < 19150/10000) := by
  obtain ⟨hp,hq,hr,_⟩ := h.metrics
  rw [hp]
  rw [side_squares.1] at hq
  rw [side_squares.2] at hr
  refine ⟨?_,⟨(sq_lt_sq₀ (by norm_num) (len_nonneg _ _)).mp ?_,
    (sq_lt_sq₀ (len_nonneg _ _) (by norm_num)).mp ?_⟩,
    ⟨(sq_lt_sq₀ (by norm_num) (len_nonneg _ _)).mp ?_,
    (sq_lt_sq₀ (len_nonneg _ _) (by norm_num)).mp ?_⟩⟩
  · unfold d
    constructor <;> linarith [u_bounds]
  all_goals linarith [u_bounds,u2_bounds]

def Free (ω : Pt → ℝ) (p q : Pt) := p ≠ q ∧ len p q < cut ∧ flow ω p q = 0

theorem Free.rev (h : Free ω p q) : Free ω q p :=
  ⟨h.1.symm,by rw [len_symm]; exact h.2.1,by rw [flow_reverse ω h.1,h.2.2,neg_zero]⟩

structure Profile (ω : Pt → ℝ) (p q r : Pt) : Prop where
  area : |turn p q r| = d*Y
  a : Free ω p q
  b : Free ω q r
  c : Free ω r p

theorem Profile.rot (h : Profile ω p q r) : Profile ω q r p :=
  ⟨by rw [turn_cycle]; exact h.area,h.b,h.c,h.a⟩

theorem Profile.swap (h : Profile ω p q r) : Profile ω q p r :=
  ⟨by rw [turn_rev,abs_neg]; exact h.area,h.a.rev,h.c.rev,h.b.rev⟩

theorem Marked.profile (h : Marked ω p q r) : Profile ω p q r := by
  obtain ⟨θ,hp,hq,hr,v,_⟩ := edge_coords h
  obtain ⟨lp,lq,lr⟩ := h.lengths
  have ne {x y : Pt} (hl : 0 < len x y) : x ≠ y := by
    rintro rfl
    simp [len] at hl
  have ep := ne (show 0 < len p q by linarith)
  have eq := ne (show 0 < len q r by linarith)
  have er := ne (show 0 < len r p by linarith)
  have hf := base_zero (base_angle ep h.metrics.1 v) hp hq
  have hs := hr.symm.add (Same.refl t)
  refine ⟨h.metrics.2.2.2,⟨ep,?_,hf⟩,⟨eq,?_,opposite_zero (hq.trans hs)⟩,⟨er,?_,?_⟩⟩
  all_goals first | (unfold cut; linarith) | rw [flow_reverse ω er.symm,opposite_zero (hp.trans hs),neg_zero]

end
end Heptagon.ShortEdge
