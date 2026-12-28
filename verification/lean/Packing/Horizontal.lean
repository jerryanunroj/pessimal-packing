module

public import Packing.Article

@[expose] public section

/- Identify the half-length parallelogram in the article's horizontal
direction. This computation does not use the global density upper bound. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Real Set Metric Filter Topology
open scoped ComplexConjugate

def half : ℂ := (d:ℂ)/2
def topLeft : ℂ := ⟨(X-d)/2,Y/2⟩
def topRight : ℂ := ⟨X/2,Y/2⟩

theorem half_re : half.re = d/2 := by simp [half]
theorem half_im : half.im = 0 := by simp [half]

theorem even_vertex (j : ℤ) : unit (2*(j:ℝ)*t) ∈ H := by
  have hv := vertices_subset t origin (vertex_in t origin (1-j))
  rwa [vertex,show origin.asC = 0 from rfl,zero_add,
    show t+t-((1-j:ℤ):ℝ)*(2*t) = 2*(j:ℝ)*t by push_cast; ring] at hv

theorem mem_H {z : ℂ} : z ∈ H ↔
    ∀ j : ℤ, z.re * cos (t-j*(2*t)) + z.im * sin (t-j*(2*t)) ≤ u := by
  have e (j : ℤ) : -t+j*(2*t) = -(t-j*(2*t)) := by ring
  simp only [H,closedCopy,mem_ofPred_eq,axes,origin,sub_zero,e,cos_neg,sin_neg,mul_neg,
    sub_neg_eq_add]

theorem conjugate {z : ℂ} (hz : z ∈ H) : conj z ∈ H := by
  rw [mem_H] at hz ⊢
  intro j
  have h := hz (1-j)
  rw [show t-((1-j:ℤ):ℝ)*(2*t) = -(t-j*(2*t)) by push_cast; ring,
    cos_neg,sin_neg] at h
  rw [Complex.conj_re,Complex.conj_im,mul_neg] at *
  linarith

theorem H_band {z : ℂ} (hz : z ∈ H) : -u ≤ z.re ∧ z.re ≤ 1 := by
  constructor
  · have h := mem_H.mp hz (-3)
    rw [show t-((-3:ℤ):ℝ)*(2*t) = π by push_cast; linarith [t_seven], cos_pi,sin_pi] at h
    linarith
  · have hb : ‖z‖ ≤ 1 := by
      have hm := mem_closedBall.mp (copy_disk t origin hz)
      rwa [show origin.asC = 0 from rfl,dist_zero_right] at hm
    exact (Complex.re_le_norm _).trans hb

theorem H_left : -(u:ℂ) ∈ H := by
  have hv := even_vertex 3
  rw [show 2*((3:ℤ):ℝ)*t = π-t by push_cast; linarith [t_seven]] at hv
  have hk := H_body.convex hv (conjugate hv) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  convert hk using 1
  apply Complex.ext <;> simp [unit,Real.cos_pi_sub,show cos t = u from rfl]; ring

theorem H_right : (1:ℂ) ∈ H := by
  have he : unit 0 = 1 := by apply Complex.ext <;> simp [unit]
  simpa [he] using even_vertex 0

theorem half_direction : half ∈ frontier (sym H) := by
  have hmem : half ∈ sym H := by
    refine ⟨_,H_right,_,H_left,?_⟩
    unfold half d
    push_cast
    ring
  refine ⟨subset_closure hmem,?_⟩
  intro hi
  have he : ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ), half + (s:ℂ) ∈ interior (sym H) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
      (show Continuous (fun s : ℝ => half + (s:ℂ)) by fun_prop)).mem_nhds (by simpa using hi))
  obtain ⟨s,hs,hw⟩ := (eventually_mem_nhdsWithin.and he).exists
  obtain ⟨p,hp,q,hq,h⟩ := interior_subset hw
  have h' := congrArg Complex.re h
  simp only [Complex.sub_re,two_mul,Complex.add_re,half_re,Complex.ofReal_re] at h'
  unfold d at h'
  linarith [(H_band hp).2,(H_band hq).1,show 0 < s from hs]


private theorem cos3 : 0 < cos (3*t) :=
  cos_pos_of_mem_Ioo ⟨by linarith [t_pos,Real.pi_pos],by linarith [t_seven,t_pos]⟩

private theorem cos5 : cos (5*t) < 0 := by rw [cos_5t]; linarith [u2_bounds.1]

private theorem sin5 : 0 < sin (5*t) := by rw [sin_5t]; exact mul_pos (mul_pos (by norm_num) v_pos) u_pos

private theorem edge_interp {a b z : ℂ} {c s : ℝ}
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ≠ 0)
    (e1 : c*a.re+s*a.im = u) (e2 : c*b.re+s*b.im = u)
    (ez : c*z.re+s*z.im = u) (h1 : a.im < z.im) (h2 : z.im < b.im) :
    z ∈ H := by
  have hd : 0 < b.im-a.im := by linarith
  let l := (b.im-z.im)/(b.im-a.im)
  let m := (z.im-a.im)/(b.im-a.im)
  have hl : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hm : 0 ≤ m := div_nonneg (by linarith) hd.le
  have hsum : l + m = 1 := by unfold l m; field_simp; ring
  have hi : (l • a + m • b).im = z.im := by
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    unfold l m; field_simp; ring
  have hval : c * (l • a + m • b).re + s * (l • a + m • b).im = u := by
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    linarith only [congrArg (fun y => l*y) e1,congrArg (fun y => m*y) e2,
      congrArg (fun y => y*u) hsum]
  rw [hi] at hval
  have hr : (l • a + m • b).re = z.re := mul_left_cancel₀ hc (by linarith)
  exact (Complex.ext hr hi) ▸ H_body.convex ha hb hl hm hsum

private theorem adjacent_value {θ α : ℝ} (he : α-θ = t ∨ α-θ = -t) :
    cos θ * (unit α).re + sin θ * (unit α).im = u := by
  have h : cos (α-θ) = u := by
    rcases he with h|h <;> rw [h] <;> simp [u]
  rw [Real.cos_sub] at h
  change cos θ * cos α + sin θ * sin α = u
  linarith

theorem topRight_mem : topRight ∈ H := by
  have h2 : unit (2*t) ∈ H := by simpa using even_vertex 1
  have h4 : unit (4*t) ∈ H := by convert even_vertex 2 using 2; push_cast; ring
  apply edge_interp h2 h4 (s := sin (3*t)) cos3.ne'
    (adjacent_value (.inr (by ring))) (adjacent_value (.inl (by ring)))
  · change cos (3*t)*(X/2)+sin (3*t)*(Y/2) = u
    linarith [contact_left]
  · change sin (2*t) < Y/2
    rw [sin_two_mul]
    change 2*v*u < Y/2
    linarith [Y_range.1,mul_le_mul v_bounds.2.le u_bounds.2.le u_pos.le (by norm_num)]
  · change Y/2 < sin (4*t)
    rw [show 4*t = π-3*t by linarith [t_seven],sin_pi_sub]
    linarith [sin3_bounds,Y_range.2]

theorem topLeft_mem : topLeft ∈ H := by
  have h6 : unit (6*t) ∈ H := by convert even_vertex 3 using 2; push_cast; ring
  have h4 : unit (4*t) ∈ H := by convert even_vertex 2 using 2; push_cast; ring
  apply edge_interp h6 h4 (s := sin (5*t)) cos5.ne
    (adjacent_value (.inl (by ring))) (adjacent_value (.inr (by ring)))
  · change cos (5*t)*((X-d)/2)+sin (5*t)*(Y/2) = u
    linarith [contact_right]
  · change sin (6*t) < Y/2
    rw [show 6*t = π-t by linarith [t_seven],sin_pi_sub]
    change v < Y/2
    linarith [v_bounds.2,Y_range.1]
  · change Y/2 < sin (4*t)
    rw [show 4*t = π-3*t by linarith [t_seven],sin_pi_sub]
    linarith [sin3_bounds,Y_range.2]


theorem top_chord : Seg H half topLeft := by
  have he : topLeft + half = topRight := by
    apply Complex.ext <;> simp [topLeft,topRight,half_re,half_im]; ring
  exact ⟨topLeft_mem,by rw [he]; exact topRight_mem⟩

theorem flip_chord {p : ℂ} (hp : Seg H half p) : Seg H half (conj p) := by
  have he : conj half = half := by apply Complex.ext <;> simp [half_im]
  exact ⟨conjugate hp.1,by simpa only [map_add,he] using conjugate hp.2⟩

theorem chord_top {p : ℂ} (hp : Seg H half p) : p.im ≤ Y/2 := by
  have h3 := mem_H.mp hp.2 (-1)
  have h5 := mem_H.mp hp.1 (-2)
  rw [show t-((-1:ℤ):ℝ)*(2*t) = 3*t by push_cast; ring,
    Complex.add_re,Complex.add_im,half_re,half_im,add_zero] at h3
  rw [show t-((-2:ℤ):ℝ)*(2*t) = 5*t by push_cast; ring] at h5
  by_contra! hg
  have hx : p.re < (X-d)/2 := by
    apply lt_of_mul_lt_mul_right _ cos3.le
    linarith [contact_left,mul_lt_mul_of_pos_right hg (show 0 < sin (3*t) by linarith [sin3_bounds])]
  linarith [contact_right,mul_lt_mul_of_neg_right hx cos5,mul_lt_mul_of_pos_right hg sin5]

theorem F_horizontal : F H half = critical := by
  apply le_antisymm
  · obtain ⟨p,q,hp,hq,he⟩ := H_body.exists_F (H_body.sym_closed.frontier_subset half_direction)
    have h1 := chord_top hp
    have h2 := chord_top (flip_chord hq)
    rw [Complex.conj_im] at h2
    rw [← he,det,half_re,half_im,Complex.sub_im,critical]
    linarith [mul_le_mul_of_nonneg_left (show p.im-q.im ≤ Y by linarith) d_pos.le]
  · have he := H_body.det_le_F top_chord (flip_chord top_chord)
    apply le_trans _ he
    rw [det,half_re,half_im,Complex.sub_im,Complex.conj_im,critical]
    change d*Y/2 ≤ d/2*(Y/2- -(Y/2)) - 0 * _
    linarith

theorem delta_horizontal_of_upper (h : packingDensity H ≤ density) :
    delta H = F H half := by
  apply le_antisymm (H_body.delta_le_F half_direction)
  have he := H_body.delta_lower_bound.trans (H_body.dlDensity_le.trans h)
  rw [H_area,← density_eq,div_le_div_iff₀
    (mul_pos (by norm_num) H_body.delta_pos) (mul_pos (by norm_num) critical_pos)] at he
  rw [F_horizontal]
  apply le_of_mul_le_mul_left _ polygon_area_pos
  linarith

end
end Pessimal.Seven

