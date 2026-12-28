module

public import PeriodicMesh.Equality
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Tactic.Module

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies liftPt reps)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

open MeasureTheory PeriodicArea Cap

private theorem direct_side (h : Face A p q r) :
    0 < side p.asC q.asC r.asC := h.direct

/-- The repeated closed triangles cover every point, including vertices
and edges. -/
theorem Triangulation.covers (T : Triangulation A a b) (hp : Seven.Periods A a b)
    (hs : Saturated H (copies A)) (x : ℂ) :
    ∃ p q r, T.Selected p q r ∧ x ∈ solid p.asC q.asC r.asC := by
  obtain ⟨n,M,h⟩ := T.enumerate hp hs
  have hc : IsClosed (unionSet M) :=
    periodic_closed hp.indep (isCompact_iUnion fun f => solid_compact (M.valid f).direct)
  have ha : ∀ᵐ z : ℂ ∂volume, z ∈ unionSet M := by
    filter_upwards [coverage M hp.indep (h.nonempty hs)] with z hz
    obtain ⟨f,k,hk⟩ := hz
    rw [piece,← tri_shift] at hk
    exact occurs M (f,0) k (tri_inside (direct_side ((h.chosen (f,0)).lift hp k).1) hk)
  have hu := (hc.ae_eq_univ_iff_eq (μ := volume)).mp (ae_eq_univ.mpr (ae_iff.mp ha))
  obtain ⟨f,k,hk⟩ := (in_union M).mp (show x ∈ unionSet M by rw [hu]; trivial)
  rw [fullPiece,← solid_shift] at hk
  exact ⟨_,_,_,(h.chosen (f,0)).lift hp k,hk⟩

namespace Delaunay

variable {C D : Pt} {x : ℂ}

/-- The minimum squared distance to a center. -/
def radiusSq (A : PlanePacking) (C : Pt) := sInf (d2 C '' A.centers)

def sites (A : PlanePacking) (C : Pt) : Set ℂ :=
  {x | toPt x ∈ A.centers ∧ d2 C (toPt x) = radiusSq A C}

def tile (A : PlanePacking) (C : Pt) := convexHull ℝ (sites A C)

theorem radius_le (C : Pt) (hp : p ∈ A.centers) : radiusSq A C ≤ d2 C p := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hp)
  rintro _ ⟨q,_,rfl⟩
  exact d2_nonneg _ _

theorem site_of_min (hp : p ∈ A.centers) (hm : ∀ q ∈ A.centers, d2 C p ≤ d2 C q) :
    p.asC ∈ sites A C := by
  refine ⟨hp,(le_csInf ⟨_,mem_image_of_mem _ hp⟩ ?_).antisymm (radius_le C hp)⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hm q hq

theorem attained (hs : Saturated H (copies A)) (C : Pt) :
    (sites A C).Nonempty ∧ radiusSq A C < 4 := by
  obtain ⟨p,hp,hd⟩ := covering hs C
  have hne : (near A C).Nonempty := ⟨p,mem_near.mpr ⟨hp,by linarith⟩⟩
  obtain ⟨q,hq,hm⟩ := Finset.exists_min_image (near A C) (d2 C) hne
  have hm' : ∀ z ∈ A.centers, d2 C q ≤ d2 C z := by
    intro z hz
    rcases le_or_gt (d2 C z) 16 with h|h
    · exact hm _ (mem_near.mpr ⟨hz,h⟩)
    · exact (mem_near.mp hq).2.trans h.le
  exact ⟨⟨_,site_of_min (mem_near.mp hq).1 hm'⟩,(radius_le C hp).trans_lt hd⟩

private theorem enclosed {a b c : ℂ} {K : Set ℂ} (h : 0 < side a b c)
    (hK : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hx : x ∈ solid a b c) : x ∈ K := by
  let u := side c a x / side a b c
  let v := side a b x / side a b c
  have hu := div_nonneg hx.2.2 h.le
  have hv := div_nonneg hx.1 h.le
  have huv : u+v ≤ 1 := by
    have he : side a b x + side b c x + side c a x = side a b c := by
      simp only [side,det,Complex.sub_re,Complex.sub_im]
      ring
    unfold u v
    rw [← add_div,div_le_one h]
    linarith only [he,hx.2.1]
  have he : a+u • (b-a)+v • (c-a) = x := by
    unfold u v
    rw [side_cycle a x c]
    exact frame_decompose (show det (b-a) (c-a) ≠ 0 from h.ne') a x
  rw [← he]
  rcases (add_nonneg hu hv).eq_or_lt with hh|hh
  · have eu : u = 0 := by unfold u; linarith only [hu,hv,hh]
    have ev : v = 0 := by unfold v; linarith only [hu,hv,hh]
    simpa only [eu,ev,zero_smul,add_zero] using ha
  have hsum : u/(u+v) + v/(u+v) = 1 := by rw [← add_div,div_self hh.ne']
  have hg := hK hb hc (div_nonneg hu hh.le) (div_nonneg hv hh.le) hsum
  convert hK.add_smul_sub_mem ha hg ⟨hh.le,huv⟩ using 1
  rw [smul_sub (u+v),smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne']
  module

/-- Every point lies in the convex hull of the sites nearest to
some point C. -/
theorem covers (hp : Seven.Periods A a b) (hs : Saturated H (copies A)) (x : ℂ) :
    ∃ C, x ∈ tile A C := by
  obtain ⟨u,v,h,hw⟩ := sparse hp 10
  obtain ⟨T⟩ := exists_tri h hw
  obtain ⟨p,q,r,hf,hx⟩ := T.covers h hs x
  obtain ⟨C,hq,hr,hm⟩ := hf.1.circle
  have h₁ := site_of_min hf.1.first hm
  have h₂ := site_of_min hf.1.second (fun z hz => hq.symm.trans_le (hm z hz))
  have h₃ := site_of_min hf.1.third (fun z hz => hr.symm.trans_le (hm z hz))
  have hsub := subset_convexHull ℝ (sites A C)
  exact ⟨C,enclosed (direct_side hf.1) (convex_convexHull ℝ _) (hsub h₁) (hsub h₂) (hsub h₃) hx⟩

end Delaunay

end
end Pessimal.Averaging.H7
