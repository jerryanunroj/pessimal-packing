module

public import Three.Transfer
public import KernelH.Angles

@[expose] public section

/- Relate the scalar contact equation to intersection of the actual
   closed copies. The same supporting directions certify feasibility
   of the whole fixed-normal region used for the variation. -/
namespace Heptagon.ShortEdge.Beam
noncomputable section
open Real Set Pessimal.Seven Pessimal.Seven.Three

variable {p q : Pt} {a b n z : ℝ} {f : Beam} {E : Vec}

private theorem axis (α : ℝ) (p : Pt) (x : ℂ) :
    (axes α p 0 x).1 = Three.proj α x - Three.proj α p.asC := by
  simp [axes,Three.proj,Pt.asC]
  ring

private theorem projection {α β : ℝ} {x : ℂ} (h : x ∈ closedCopy α p)
    (he : Same β α) : Three.proj β x - Three.proj β p.asC ≤ u := by
  rw [← same_copy he p] at h
  rw [← axis]
  exact h 0

private theorem between (α β θ : ℝ) (x : ℂ) :
    sin (β-α) * Three.proj θ x =
      sin (β-θ)*Three.proj α x + sin (θ-α)*Three.proj β x := by
  simp only [Three.proj,sin_sub]
  ring

/-- Projection between two neighboring side normals is bounded by
    projection of their common vertex, including both endpoints. -/
private theorem vertex_projection {α κ : ℝ} {x : ℂ} (h : x ∈ closedCopy α p)
    (hk : |κ| ≤ t) : Three.proj (α+t+κ) x - Three.proj (α+t+κ) p.asC ≤ cos κ := by
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  have hp : 0 < sin (2*t) := sin_pos_of_pos_of_lt_pi (by linarith [t_pos])
    (by linarith [t_seven,t_pos])
  have ha : 0 ≤ sin (t-κ) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [t_seven,t_pos])
  have hb : 0 ≤ sin (t+κ) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [t_seven,t_pos])
  have eq (w : ℂ) : sin (2*t)*Three.proj (α+t+κ) w =
      sin (t-κ)*Three.proj α w + sin (t+κ)*Three.proj (α+2*t) w := by
    simpa only [add_sub_cancel_left,show α+2*t-(α+t+κ)=t-κ by ring,
      show α+t+κ-α=t+κ by ring] using between α (α+2*t) (α+t+κ) w
  have hs : sin (2*t)*cos κ = sin (t-κ)*u+sin (t+κ)*u := by
    rw [sin_two_mul,sin_sub,sin_add,u]
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,eq,eq,hs]
  linarith only [mul_le_mul_of_nonneg_left (projection h (Same.refl α)) ha,
    mul_le_mul_of_nonneg_left (projection h (show Same (α+2*t) α from
      ⟨1,by push_cast; ring⟩)) hb]

/-- When the normal projection is tight, the offset interval puts
    the other copy's supporting vertex on the closed side segment. -/
private theorem transverse_bound (s : f.Source a b) (e : f.Fits E)
    (hg : f.g = false) (he : f.a E = height f.z) :
    |f.y E + sin (t*f.z)| ≤ v := by
  let κ := t*f.z
  let ε := f.eps E
  have hk : |κ| ≤ t := by
    rw [show κ = t*f.z from rfl,abs_mul,abs_of_pos t_pos]
    exact mul_le_of_le_one_right t_pos.le s.z_unit
  obtain ⟨kl,kh⟩ := abs_le.mp hk
  have hε : 0 < cos ε := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  have h₀ : f.y E * cos ε = (u+cos κ) * sin ε := by
    obtain ⟨ha,hy⟩ := coords s e
    rw [hy,← show f.a E = u+cos κ from he,ha]
    unfold ε
    ring
  have hoff := offset s e
  simp only [mem_Icc,lo,hi,hg,sg,Bool.false_eq_true,ite_false] at hoff
  have h₁ : -(t+κ)/2 ≤ ε ∧ ε ≤ (t-κ)/2 := by
    unfold ε κ
    constructor <;> linarith
  have h₂ : 0 ≤ sin (ε+t)+sin (ε+κ) := by
    rw [sin_add_sin]
    exact mul_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith [t_pos,t_seven])))
      (cos_pos_of_mem_Ioo ⟨by linarith [t_pos,t_seven],by linarith [t_pos,t_seven]⟩).le
  have h₃ : sin (ε-t)+sin (ε+κ) ≤ 0 := by
    rw [sin_add_sin]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [t_pos,t_seven])))
      (cos_pos_of_mem_Ioo ⟨by linarith [t_pos,t_seven],by linarith [t_pos,t_seven]⟩).le
  rw [sin_add,sin_add] at h₂
  rw [sin_sub,sin_add] at h₃
  change |f.y E+sin κ| ≤ sin t
  rw [abs_le]
  unfold u at h₀
  constructor <;> apply le_of_mul_le_mul_right _ hε <;> linarith only [h₀,h₂,h₃]

private theorem axes_tip (p q : Pt) (n κ : ℝ) :
    axes n p 0 (vertex (n+π-t-κ) q 0) =
      (dot (dir n) (vec p q) - cos κ,cross (dir n) (vec p q) + sin κ) := by
  have he : vertex (n+π-t-κ) q 0 = q.asC + unit ((n-κ)+π) := by
    simp only [vertex,Int.cast_zero,zero_mul,sub_zero]
    rw [show n+π-t-κ+t = (n-κ)+π by ring]
  rw [he]
  have hc := Real.sin_sq_add_cos_sq n
  simp only [axes,Int.cast_zero,zero_mul,add_zero,cos_neg,sin_neg,Complex.add_re,
    Complex.add_im,Pt.asC,unit,cos_add_pi,sin_add_pi,cos_sub,sin_sub,dot,dir,vec,cross]
  apply Prod.ext <;> dsimp only
  · linarith only [congrArg (fun x : ℝ => x*cos κ) hc]
  · linarith only [congrArg (fun x : ℝ => x*sin κ) hc]

private theorem minus (s : f.Source a b) (e : f.Fits (vec p q)) (hg : f.g = false) :
    Disjoint (interior (closedCopy a p)) (interior (closedCopy b q)) ∧
    ((closedCopy a p ∩ closedCopy b q).Nonempty ↔ f.a (vec p q) = height f.z) := by
  obtain ⟨n,hn,ha⟩ := s.normal
  simp only [hg,Bool.false_eq_true,ite_false] at ha
  let κ := t*f.z
  let β := n+π-t-κ
  have hb : Same β b := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := s.phase
    exact ⟨i-j+3,by unfold β κ; push_cast; linarith [t_seven]⟩
  have hk : |κ| ≤ t := by
    rw [show κ=t*f.z from rfl,abs_mul,abs_of_pos t_pos]
    exact mul_le_of_le_one_right t_pos.le s.z_unit
  rw [← same_copy ha p,← same_copy hb q]
  have hs (x : ℂ) (hx : x ∈ closedCopy β q) :
      Three.proj n q.asC - Three.proj n x ≤ cos κ := by
    have h := vertex_projection hx hk
    rw [show β+t+κ = n+π by unfold β; ring] at h
    simp only [Three.proj,cos_add_pi,sin_add_pi] at h ⊢
    linarith only [h]
  have hE : f.a (vec p q) = Three.proj n q.asC - Three.proj n p.asC := by
    rw [Beam.a,hn]
    simp only [Three.proj,dir,dot,vec,Pt.asC]
    ring
  have ha' : u+cos κ ≤ f.a (vec p q) := e.normal
  constructor
  · rw [disjoint_left,← openCopy_interior]
    intro x hx hy
    have h := openCopy_def.mp hx 0
    rw [axis] at h
    linarith only [h,hs x (interior_subset hy),hE,ha']
  constructor
  · rintro ⟨x,hx,hy⟩
    change f.a (vec p q) = u+cos κ
    linarith only [projection hx (Same.refl n),hs x hy,hE,ha']
  · intro h
    refine ⟨vertex β q 0,?_,vertices_subset β q (vertex_in β q 0)⟩
    obtain ⟨x,hx,hex⟩ := side_in_hull n p 0 (transverse_bound s e hg h)
    rw [← closedCopy_hull] at hx
    have eq : vertex β q 0 = x := by
      apply axes_inj n p 0
      unfold β
      rw [axes_tip,hex,← hn]
      change (f.a (vec p q) - cos κ,f.y (vec p q)+sin κ) = _
      rw [h,height,show κ = t*f.z from rfl,add_sub_cancel_right]
    exact eq.symm ▸ hx

private def back (f : Beam) : Beam := ⟨!f.g,-f.z,-f.N⟩

private theorem source_back (s : f.Source a b) : f.back.Source b a := by
  obtain ⟨n,hn,h⟩ := s.normal
  refine ⟨by simpa [back] using s.z_unit,?_,n+π,by rw [back,hn,neg_dir],?_⟩
  · simpa only [back,mul_neg,neg_sub] using s.phase.neg
  obtain ⟨k,hk⟩ := h
  cases g : f.g <;> simp [g,back] at hk ⊢
  · exact ⟨k,by linarith⟩
  · exact ⟨k+7,by push_cast; linarith [t_seven]⟩

private theorem fits_back (e : f.Fits (vec p q)) : f.back.Fits (vec q p) := by
  rw [vec_rev]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [back,Beam.a,height] using e.normal
  · simpa [left,blade,lo,y,a,back,sg_not] using e.lower
  · simpa [right,blade,hi,y,a,back,sg_not] using e.upper
  · simpa using e.short

/-- For every allowed separating normal, the linear constraints give
    disjoint interiors. Tightness is equivalent to actual contact. -/
theorem separation (s : f.Source a b) (e : f.Fits (vec p q)) :
    Disjoint (interior (closedCopy a p)) (interior (closedCopy b q)) ∧
    ((closedCopy a p ∩ closedCopy b q).Nonempty ↔ f.a (vec p q) = height f.z) := by
  cases hg : f.g
  · exact minus s e hg
  obtain ⟨h,h'⟩ := minus (source_back s) (fits_back e) (by simp [back,hg])
  refine ⟨h.symm,?_⟩
  rw [inter_comm,h',vec_rev p q]
  simp [back,Beam.a,height]

end
end Heptagon.ShortEdge.Beam
