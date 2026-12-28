module

public import Universal.FanCover
public import Packing.Family

@[expose] public section

/- Closed counterclockwise triangles and the open sets used for the
area sum. Away from the vertices, two opposite occurrences of an edge
suffice to give a neighborhood in the union. -/
namespace Pessimal.Averaging.H7.PeriodicArea
noncomputable section
open Set Filter Topology MeasureTheory Cap

variable {a b c d x : ℂ} {S : Set ℂ}

def solid (a b c : ℂ) :=
  {x | 0 ≤ side a b x ∧ 0 ≤ side b c x ∧ 0 ≤ side c a x}

theorem solid_rotate (a b c : ℂ) : solid b c a = solid a b c := by
  ext x
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

private theorem side_shift (u a b x : ℂ) : side (u+a) (u+b) (u+x) = side a b x := by
  rw [side,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  rfl

theorem solid_shift (u a b c : ℂ) :
    solid (u+a) (u+b) (u+c) = translate u (solid a b c) := by
  ext x
  constructor
  · intro hx
    refine ⟨x-u,?_,add_sub_cancel _ _⟩
    simpa only [solid,mem_ofPred_eq,← side_shift u a b (x-u),← side_shift u b c (x-u),
      ← side_shift u c a (x-u),add_sub_cancel] using hx
  · rintro ⟨x,hx,rfl⟩
    simpa only [solid,mem_ofPred_eq,side_shift] using hx

theorem tri_shift (u a b c : ℂ) :
    tri (u+a) (u+b) (u+c) = translate u (tri a b c) := by
  ext x
  constructor
  · rintro ⟨s,t,hs,ht,he,rfl⟩
    exact ⟨_,⟨s,t,hs,ht,he,rfl⟩,by simp only [add_sub_add_left_eq_sub,add_assoc]⟩
  · rintro ⟨_,⟨s,t,hs,ht,he,rfl⟩,rfl⟩
    exact ⟨s,t,hs,ht,he,by simp only [add_sub_add_left_eq_sub,add_assoc]⟩

private theorem side_total (a b c x : ℂ) :
    side a b x + side b c x + side c a x = side a b c := by
  simp only [side,det,Complex.sub_re,Complex.sub_im]
  ring

private theorem barycentric (h : 0 < side a b c) (x : ℂ) :
    a + (side c a x / side a b c) • (b-a) + (side a b x / side a b c) • (c-a) = x := by
  rw [side_cycle a x c]
  exact frame_decompose (show det (b-a) (c-a) ≠ 0 from h.ne') a x

private theorem side_cont (a b : ℂ) : Continuous (side a b) := by
  change Continuous (fun x => det (b-a) (x-a))
  unfold det
  fun_prop

theorem solid_compact (h : 0 < side a b c) : IsCompact (solid a b c) := by
  have hc : IsClosed (solid a b c) :=
    (isClosed_le continuous_const (side_cont a b)).inter
      ((isClosed_le continuous_const (side_cont b c)).inter
        (isClosed_le continuous_const (side_cont c a)))
  let J := Icc (0:ℝ) 1
  let f (u : ℝ × ℝ) := a + u.1 • (b-a) + u.2 • (c-a)
  have hk : IsCompact (f '' (J ×ˢ J)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold f; fun_prop)
  apply hk.of_isClosed_subset hc
  rintro x ⟨h₁,h₂,h₃⟩
  have he := side_total a b c x
  exact ⟨(_, _),⟨⟨div_nonneg h₃ h.le,(div_le_one h).mpr (by linarith)⟩,
    div_nonneg h₁ h.le,(div_le_one h).mpr (by linarith)⟩,barycentric h x⟩

private theorem sides_at (a b c : ℂ) (s t : ℝ) :
    let z := a + s • (b-a) + t • (c-a)
    side a b z = t*side a b c ∧ side b c z = (1-s-t)*side a b c ∧
      side c a z = s*side a b c := by
  simp only [side,det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  constructor
  · ring
  · constructor <;> ring

theorem tri_inside (h : 0 < side a b c) : tri a b c ⊆ solid a b c := by
  rintro _ ⟨s,t,hs,ht,he,rfl⟩
  obtain ⟨h1,h2,h3⟩ := sides_at a b c s t
  unfold solid
  rw [mem_ofPred_eq,h1,h2,h3]
  exact ⟨(mul_pos ht h).le,(mul_pos (by linarith : 0 < 1-s-t) h).le,(mul_pos hs h).le⟩

theorem solid_ae (h : 0 < side a b c) : solid a b c =ᵐ[volume] tri a b c := by
  have h1 : 0 < side b c a := by rw [← side_cycle]; exact h
  have h2 : 0 < side c a b := by rw [side_cycle]; exact h
  filter_upwards [side_ae_ne h.ne',side_ae_ne h1.ne',side_ae_ne h2.ne'] with z hz hz' hz''
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨_,_,div_pos (lt_of_le_of_ne hc hz''.symm) h,div_pos (lt_of_le_of_ne ha hz.symm) h,
      ?_,(barycentric h z).symm⟩
    rw [← add_div,div_lt_one h]
    linarith only [side_total a b c z,lt_of_le_of_ne hb hz'.symm]
  · exact fun hz => tri_inside h hz

theorem solid_positive (h : 0 < side a b c) : 0 < volume (solid a b c) := by
  apply lt_of_lt_of_le _ (measure_mono (tri_inside h))
  refine (tri_open (show det (b-a) (c-a) ≠ 0 from h.ne')).measure_pos volume ?_
  exact ⟨_,1/3,1/3,by norm_num,by norm_num,by norm_num,rfl⟩

private theorem edge_param (h : 0 < side a b c) (hx : x ∈ solid a b c)
    (ha : x ≠ a) (hb : x ≠ b) (he : side a b x = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = a + t • (b-a) := by
  let t := side c a x / side a b c
  have ht : a + t • (b-a) = x := by
    simpa only [he,zero_div,zero_smul,add_zero] using barycentric h x
  have hm : 0 ≤ t := div_nonneg hx.2.2 h.le
  have hM : t ≤ 1 := (div_le_one h).mpr (by linarith only [side_total a b c x,he,hx.2.1])
  refine ⟨t,lt_of_le_of_ne hm ?_,lt_of_le_of_ne hM ?_,ht.symm⟩
  · intro eq
    rw [← eq,zero_smul,add_zero] at ht
    exact ha ht.symm
  · intro eq
    rw [eq,one_smul,add_sub_cancel] at ht
    exact hb ht.symm

private theorem across (h : 0 < side a b c) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hx : x = a + t • (b-a)) :
    ∀ᶠ y in 𝓝 x, 0 < side b c y ∧ 0 < side c a y := by
  have h1 : 0 < side b c x := by
    rw [hx,← add_zero (a + t • (b-a)),← zero_smul ℝ (c-a),(sides_at a b c t 0).2.1]
    exact mul_pos (by linarith) h
  have h2 : 0 < side c a x := by
    rw [hx,← add_zero (a + t • (b-a)),← zero_smul ℝ (c-a),(sides_at a b c t 0).2.2]
    exact mul_pos ht h
  exact ((side_cont b c).tendsto x).eventually (eventually_gt_nhds h1) |>.and
    (((side_cont c a).tendsto x).eventually (eventually_gt_nhds h2))

private theorem edge_interior (h : 0 < side a b c)
    (hx : x ∈ solid a b c) (ha : x ≠ a) (hb : x ≠ b) (he : side a b x = 0)
    (hS : solid a b c ⊆ S) (hn : ∃ d, 0 < side b a d ∧ solid b a d ⊆ S) :
    x ∈ interior S := by
  obtain ⟨t,ht,ht',hx'⟩ := edge_param h hx ha hb he
  obtain ⟨d,hd,hD⟩ := hn
  have hx'' : x = b + (1-t) • (a-b) := by
    rw [hx',sub_smul,one_smul,smul_sub,smul_sub]
    abel
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [across h ht ht' hx',across hd (sub_pos.mpr ht') (by linarith) hx''] with y hy hy'
  rcases le_total 0 (side a b y) with he | he
  · exact hS ⟨he,hy.1.le,hy.2.le⟩
  · have he' : side b a y = -side a b y := by
      simp only [side,det,Complex.sub_re,Complex.sub_im]
      ring
    exact hD ⟨he'.symm ▸ neg_nonneg.mpr he,hy'.1.le,hy'.2.le⟩


theorem filled (h : 0 < side a b c)
    (hx : x ∈ solid a b c) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c)
    (hS : solid a b c ⊆ S)
    (hn₁ : ∃ d, 0 < side b a d ∧ solid b a d ⊆ S)
    (hn₂ : ∃ d, 0 < side c b d ∧ solid c b d ⊆ S)
    (hn₃ : ∃ d, 0 < side a c d ∧ solid a c d ⊆ S) :
    x ∈ interior S := by
  rcases hx.1.eq_or_lt with he | h₁
  · exact edge_interior h hx ha hb he.symm hS hn₁
  rcases hx.2.1.eq_or_lt with he | h₂
  · exact edge_interior (a:=b) (b:=c) (c:=a) (by rwa [← side_cycle])
      (by rwa [solid_rotate]) hb hc he.symm (by rwa [solid_rotate]) hn₂
  rcases hx.2.2.eq_or_lt with he | h₃
  · exact edge_interior (a:=c) (b:=a) (c:=b) (by rwa [side_cycle])
      (by rwa [← solid_rotate c a b]) hc ha he.symm (by rwa [← solid_rotate c a b]) hn₃
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [((side_cont a b).tendsto x).eventually (eventually_gt_nhds h₁),
    ((side_cont b c).tendsto x).eventually (eventually_gt_nhds h₂),
    ((side_cont c a).tendsto x).eventually (eventually_gt_nhds h₃)] with y h₁' h₂' h₃'
  exact hS ⟨h₁'.le,h₂'.le,h₃'.le⟩

end
end Pessimal.Averaging.H7.PeriodicArea
