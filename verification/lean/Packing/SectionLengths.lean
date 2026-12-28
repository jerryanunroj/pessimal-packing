module

public import Packing.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Pessimal.Horizontal
noncomputable section
open Set Filter Topology Metric
open scoped Classical

variable {K : Set ℂ} {x y t u v : ℝ} {p q : ℂ}

def heights (K : Set ℂ) := Complex.im '' K

def bottom (K : Set ℂ) := sInf (heights K)
def top (K : Set ℂ) := sSup (heights K)

def fiber (K : Set ℂ) (y : ℝ) := Complex.re '' (K ∩ {z : ℂ | z.im = y})

/-- Length of the section at height y, including a singleton section. -/
def length (K : Set ℂ) (y : ℝ) := sSup (fiber K y) - sInf (fiber K y)

theorem heights_compact (hK : Body K) : IsCompact (heights K) :=
  hK.compact.image Complex.continuous_im

theorem heights_nonempty (hK : Body K) : (heights K).Nonempty :=
  (hK.interior_nonempty.mono interior_subset).image _

theorem bottom_mem (hK : Body K) : bottom K ∈ heights K :=
  (heights_compact hK).sInf_mem (heights_nonempty hK)

theorem top_mem (hK : Body K) : top K ∈ heights K :=
  (heights_compact hK).sSup_mem (heights_nonempty hK)

theorem heights_convex (hK : Body K) : Convex ℝ (heights K) :=
  hK.convex.linear_image Complex.imLm

theorem heights_eq (hK : Body K) : heights K = Icc (bottom K) (top K) := by
  apply Subset.antisymm _ ((heights_convex hK).ordConnected.out (bottom_mem hK) (top_mem hK))
  intro y hy
  exact ⟨csInf_le (heights_compact hK).bddBelow hy,le_csSup (heights_compact hK).bddAbove hy⟩

theorem mem_fiber : x ∈ fiber K y ↔ (⟨x,y⟩ : ℂ) ∈ K := by
  constructor
  · rintro ⟨z,⟨hz,hy⟩,rfl⟩
    exact (Complex.ext (show (⟨z.re,y⟩ : ℂ).re = z.re from rfl) (Eq.symm hy)).symm ▸ hz
  · exact fun hz => ⟨_,⟨hz,rfl⟩,rfl⟩

theorem fiber_compact (hK : Body K) (y : ℝ) : IsCompact (fiber K y) :=
  (hK.compact.inter_right (isClosed_eq Complex.continuous_im continuous_const)).image
    Complex.continuous_re

theorem fiber_nonempty (hy : y ∈ heights K) : (fiber K y).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨_,_,⟨hz,rfl⟩,rfl⟩

theorem fiber_eq (hK : Body K) (hy : y ∈ heights K) :
    fiber K y = Icc (sInf (fiber K y)) (sSup (fiber K y)) := by
  have hc := fiber_compact hK y
  have hn := fiber_nonempty hy
  have hv : Convex ℝ (fiber K y) := by
    apply Convex.linear_image _ Complex.reLm
    refine hK.convex.inter ?_
    intro p hp q hq a b _ _ hab
    change (a • p + b • q).im = y
    rw [Complex.add_im,Complex.smul_im,Complex.smul_im,show p.im=y from hp,
      show q.im=y from hq,← add_smul,hab,one_smul]
  exact Subset.antisymm (fun _ hx => ⟨csInf_le hc.bddBelow hx,le_csSup hc.bddAbove hx⟩)
    (hv.ordConnected.out (hc.sInf_mem hn) (hc.sSup_mem hn))

theorem endpoints (hK : Body K) (hy : y ∈ heights K) :
    ∃ p ∈ K, ∃ q ∈ K, p.im = y ∧ q.im = y ∧ q.re - p.re = length K y := by
  have hc := fiber_compact hK y
  have hn := fiber_nonempty hy
  exact ⟨_,mem_fiber.mp (hc.sInf_mem hn),_,mem_fiber.mp (hc.sSup_mem hn),rfl,rfl,rfl⟩

theorem length_nonneg (hK : Body K) (hy : y ∈ heights K) : 0 ≤ length K y := by
  obtain ⟨x,hx⟩ := fiber_nonempty hy
  have hc := fiber_compact hK y
  exact sub_nonneg.mpr ((csInf_le hc.bddBelow hx).trans (le_csSup hc.bddAbove hx))

theorem chord_le (hK : Body K) (hp : p ∈ K) (hq : q ∈ K) (hp' : p.im = y) (hq' : q.im = y) :
    q.re - p.re ≤ length K y := by
  have hc := fiber_compact hK y
  exact sub_le_sub (le_csSup hc.bddAbove ⟨q,⟨hq,hq'⟩,rfl⟩)
    (csInf_le hc.bddBelow ⟨p,⟨hp,hp'⟩,rfl⟩)

private theorem move (hp : p ∈ interior K) (v : ℂ) : ∃ t : ℝ, 0 < t ∧ p+t • v ∈ K := by
  have hf : Continuous (fun t : ℝ => p+t • v) := by fun_prop
  have hg : ∀ᶠ t : ℝ in 𝓝[>] 0, p+t • v ∈ K := by
    apply ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    simpa using eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hp)
  exact (eventually_mem_nhdsWithin.and hg).exists

theorem interior_bounds (hK : Body K) (hp : p ∈ interior K) :
    p.im ∈ Ioo (bottom K) (top K) := by
  obtain ⟨u,hu,h₁⟩ := move hp (-Complex.I)
  obtain ⟨v,hv,h₂⟩ := move hp Complex.I
  have hl := ((heights_eq hK).le (show _ ∈ heights K from ⟨_,h₁,rfl⟩)).1
  have hr := ((heights_eq hK).le (show _ ∈ heights K from ⟨_,h₂,rfl⟩)).2
  simp only [Complex.add_im,Complex.smul_im,Complex.neg_im,Complex.I_im,smul_eq_mul] at hl hr
  constructor <;> linarith

theorem interior_chord_lt (hK : Body K) (hp : p ∈ K) (hq : q ∈ interior K)
    (hp' : p.im = y) (hq' : q.im = y) : q.re - p.re < length K y := by
  obtain ⟨v,hv,h⟩ := move hq 1
  have hh := chord_le hK hp h hp' (by simp [hq'])
  simp only [Complex.add_re,Complex.smul_re,Complex.one_re,smul_eq_mul] at hh
  linarith

theorem strict_concavity (hK : Body K) (hs : StrictConvex ℝ K) :
    StrictConcaveOn ℝ (heights K) (length K) := by
  refine ⟨heights_convex hK,?_⟩
  intro x hx y hy hn a b ha hb hab
  obtain ⟨p,hp,q,hq,ep,eq,he⟩ := endpoints hK hx
  obtain ⟨r,hr,s,hs',er,es,hf⟩ := endpoints hK hy
  have hl := hs hp hr (fun e => hn (ep.symm.trans ((congrArg Complex.im e).trans er))) ha hb hab
  have hu := hs hq hs' (fun e => hn (eq.symm.trans ((congrArg Complex.im e).trans es))) ha hb hab
  have hh := interior_chord_lt hK (interior_subset hl) hu (y := a • x + b • y)
    (by simp only [Complex.add_im,Complex.smul_im,ep,er])
    (by simp only [Complex.add_im,Complex.smul_im,eq,es])
  rw [← he,← hf]
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul] at hh ⊢
  linarith only [hh]

theorem interior_of_length_pos (hK : Body K) (hs : StrictConvex ℝ K)
    (hy : y ∈ heights K) (h : 0 < length K y) : y ∈ Ioo (bottom K) (top K) := by
  obtain ⟨p,hp,q,hq,ep,eq,he⟩ := endpoints hK hy
  have hn : p ≠ q := by rintro rfl; rw [← he,sub_self] at h; exact (lt_irrefl _) h
  have hv := hs hp hq hn (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hi := interior_bounds hK hv
  rw [Complex.add_im,Complex.smul_im,Complex.smul_im,ep,eq,← add_smul,
    show (1:ℝ)/2+1/2 = 1 by norm_num,one_smul] at hi
  exact hi

theorem length_bottom (hK : Body K) (hs : StrictConvex ℝ K) : length K (bottom K) = 0 := by
  refine (length_nonneg hK (bottom_mem hK)).eq_or_lt.resolve_right ?_ |>.symm
  exact fun h => (lt_irrefl _) (interior_of_length_pos hK hs (bottom_mem hK) h).1

theorem length_top (hK : Body K) (hs : StrictConvex ℝ K) : length K (top K) = 0 := by
  refine (length_nonneg hK (top_mem hK)).eq_or_lt.resolve_right ?_ |>.symm
  exact fun h => (lt_irrefl _) (interior_of_length_pos hK hs (top_mem hK) h).2

/-- Upper semicontinuity follows from compactness of the pairs of
endpoints in the body, including at the extreme heights. -/
private theorem length_upper (hK : Body K) (ht : length K y < t) :
    ∀ᶠ u in 𝓝[heights K] y, length K u < t := by
  let D := ((K ×ˢ K) ∩ {z : ℂ × ℂ | z.1.im = z.2.im}) ∩
    {z : ℂ × ℂ | t ≤ z.2.re-z.1.re}
  let f := fun z : ℂ × ℂ => z.1.im
  have hc : IsCompact D := by
    apply IsCompact.inter_right _ (isClosed_le continuous_const (by fun_prop))
    exact (hK.compact.prod hK.compact).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  have hn : y ∈ (f '' D)ᶜ := by
    rintro ⟨⟨p,q⟩,⟨⟨⟨hp,hq⟩,h₁⟩,h₂⟩,he⟩
    change p.im = q.im at h₁
    exact ht.not_ge (le_trans h₂ (chord_le hK hp hq he (h₁.symm.trans he)))
  have ha : ∀ᶠ u in 𝓝[heights K] y, u ∈ (f '' D)ᶜ :=
    mem_nhdsWithin_of_mem_nhds ((hc.image (by unfold f; fun_prop)).isClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [ha,eventually_mem_nhdsWithin] with u hu hu'
  obtain ⟨p,hp,q,hq,h₁,h₂,he⟩ := endpoints hK hu'
  exact lt_of_not_ge (fun hn => hu ⟨(p,q),⟨⟨⟨hp,hq⟩,h₁.trans h₂.symm⟩,hn.trans_eq he.symm⟩,h₁⟩)

theorem length_continuous (hK : Body K) (hs : StrictConvex ℝ K) :
    ContinuousOn (length K) (heights K) := by
  intro y hy
  rcases (length_nonneg hK hy).eq_or_lt with h|h
  · apply tendsto_order.mpr
    refine ⟨?_,fun _ ht => length_upper hK ht⟩
    intro t ht
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact (ht.trans_eq h.symm).trans_le (length_nonneg hK hx)
  · have hi : y ∈ interior (heights K) := by
      rw [heights_eq hK,interior_Icc]
      exact interior_of_length_pos hK hs hy h
    exact ((strict_concavity hK hs).concaveOn.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hi)).continuousWithinAt

end
end Pessimal.Horizontal
