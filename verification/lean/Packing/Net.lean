module

public import Packing.Seven

@[expose] public section

/- Represent a periodic family by its centers with exactly periodic marks.
An angle representative is chosen just once on each orbit of centers. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set Metric MeasureTheory
open scoped Classical

variable {a b : ℂ} {p q : Pt} {u v w : ℝ} {S : Set (Set ℂ)}

theorem d2_complex (p q : Pt) : d2 p q = ‖q.asC-p.asC‖^2 := by
  simp only [d2,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Pt.asC]
  ring

theorem closedCopy_center (he : closedCopy u p = closedCopy v q) : p = q := by
  let H := {z : ℂ | d2 p q ≤
    2 * ((q.x-p.x)*(z.re-p.x) + (q.y-p.y)*(z.im-p.y))}
  have hc : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,Complex.add_re,
      Complex.add_im,smul_eq_mul] at hx hy ⊢
    rw [show b = 1-a by linarith] at hb ⊢
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  have hs : vertices u p ⊆ H := by
    rintro _ ⟨j,hj,rfl⟩
    let z := vertex u p j
    have hp : ‖z - p.asC‖^2 = 1 := by simp [z,vertex,unit_norm]
    have hq : ‖z - q.asC‖^2 ≤ 1 := by
      have hv : z ∈ closedCopy u p := vertices_subset u p (vertex_in _ _ _)
      rw [he] at hv
      have hk := mem_closedBall.mp (copy_disk v q hv)
      rw [dist_eq_norm] at hk
      simpa using pow_le_pow_left₀ (norm_nonneg _) hk 2
    change d2 p q ≤ 2 * ((q.x-p.x)*(z.re-p.x) + (q.y-p.y)*(z.im-p.y))
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Pt.asC] at hp hq
    unfold d2
    linarith only [hp,hq]
  have hh : closedCopy u p ⊆ H := by rw [closedCopy_hull]; exact convexHull_min hs hc
  have hn := hh (interior_subset (open_at_center u p))
  simp only [H,mem_ofPred_eq,Pt.asC,sub_self,mul_zero,add_zero] at hn
  exact by_contra fun h => (d2_pos h).not_ge hn

theorem translate_closedCopy (x : ℂ) (w : ℝ) (p : Pt) :
    translate x (closedCopy w p) = closedCopy w (toPt (x+p.asC)) := by
  have he (j : ℤ) (z : ℂ) : axes w (toPt (x+p.asC)) j (x+z) = axes w p j z := by
    simp only [axes,toPt,Pt.asC,Complex.add_re,Complex.add_im,add_sub_add_left_eq_sub]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩ j
    rw [he]
    exact hy j
  · intro hz
    refine ⟨z-x,?_,add_sub_cancel _ _⟩
    intro j
    rw [← he,add_sub_cancel]
    exact hz j


def liftPt (a b : ℂ) (n : ℤ × ℤ) (p : Pt) : Pt :=
  toPt (periodVec a b n + p.asC)

theorem liftPt_asC (a b : ℂ) (n : ℤ × ℤ) (p : Pt) :
    (liftPt a b n p).asC = periodVec a b n + p.asC := rfl

@[simp] theorem liftPt_zero (a b : ℂ) (p : Pt) : liftPt a b 0 p = p := by simp [liftPt]

theorem liftPt_comp (a b : ℂ) (n m : ℤ × ℤ) (p : Pt) :
    liftPt a b n (liftPt a b m p) = liftPt a b (n+m) p := by
  simp only [liftPt,asC_toPt,periodVec_add,add_assoc]

theorem liftPt_inj (a b : ℂ) (n : ℤ × ℤ) : Function.Injective (liftPt a b n) := by
  intro p q hp
  have he := congrArg (liftPt a b (-n)) hp
  simpa only [liftPt_comp,neg_add_cancel,liftPt_zero] using he

theorem liftPt_isometry (a b : ℂ) (n : ℤ × ℤ) (p q : Pt) :
    d2 (liftPt a b n p) (liftPt a b n q) = d2 p q := by
  rw [d2_complex,d2_complex,liftPt_asC,liftPt_asC,add_sub_add_left_eq_sub]

theorem cellIndex_lift (h : det a b ≠ 0) (n : ℤ × ℤ) (p : Pt) :
    cellIndex h (liftPt a b n p).asC = n + cellIndex h p.asC := by
  have hp := (mem_translate_cell_iff h (z := p.asC)).mpr rfl
  rw [← mem_translate_cell_iff h,periodVec_add,← translate_comp]
  exact ⟨_,hp,rfl⟩

def reduced (h : det a b ≠ 0) (p : Pt) : Pt := liftPt a b (-(cellIndex h p.asC)) p

theorem reduced_lift (h : det a b ≠ 0) (n : ℤ × ℤ) (p : Pt) :
    reduced h (liftPt a b n p) = reduced h p := by
  rw [reduced,cellIndex_lift,liftPt_comp,reduced]
  congr 1
  abel

theorem lift_reduced (h : det a b ≠ 0) (p : Pt) :
    liftPt a b (cellIndex h p.asC) (reduced h p) = p := by
  rw [reduced,liftPt_comp,add_neg_cancel,liftPt_zero]

theorem reduced_mem (h : det a b ≠ 0) (p : Pt) : (reduced h p).asC ∈ cell a b := by
  have he : cellIndex h (reduced h p).asC = 0 := by
    rw [reduced,cellIndex_lift,neg_add_cancel]
  simpa using (mem_translate_cell_iff h).mpr he

theorem liftPt_unique (h : det a b ≠ 0) {n m : ℤ × ℤ}
    (hp : p.asC ∈ cell a b) (hq : q.asC ∈ cell a b)
    (he : liftPt a b n p = liftPt a b m q) : n = m ∧ p = q := by
  have hi (z : Pt) (hz : z.asC ∈ cell a b) : cellIndex h z.asC = 0 :=
    (mem_translate_cell_iff h).mp (by simpa)
  have eq := congrArg (fun z => cellIndex h z.asC) he
  simp only [cellIndex_lift,hi p hp,hi q hq,add_zero] at eq
  subst m
  exact ⟨rfl,liftPt_inj _ _ _ he⟩

structure Periods (A : PlanePacking) (a b : ℂ) : Prop where
  indep : det a b ≠ 0
  mem : ∀ n p, p ∈ A.centers → liftPt a b n p ∈ A.centers
  mark : ∀ n p, A.mark (liftPt a b n p) = A.mark p

def copies (A : PlanePacking) : Set (Set ℂ) :=
  {H | ∃ p ∈ A.centers, H = closedCopy (A.mark p) p}

theorem copies_sUnion (A : PlanePacking) : ⋃₀ copies A = A.covered := by
  ext z
  simp only [copies,mem_sUnion,mem_ofPred_eq,PlanePacking.covered,mem_iUnion]
  constructor
  · rintro ⟨H,⟨p,hp,rfl⟩,hz⟩
    exact ⟨p,hp,hz⟩
  · rintro ⟨p,hp,hz⟩
    exact ⟨_,⟨p,hp,rfl⟩,hz⟩


/-- Any periodic heptagon packing admits a periodic angle representative
at every center. -/
theorem represent (hs : Pessimal.Family regular S) (hper : DoublyPeriodic S) :
    ∃ A a b, Periods A a b ∧ S = copies A := by
  obtain ⟨a,b,hab,hper⟩ := hper
  let C : Set Pt := {p | ∃ w, closedCopy w p ∈ S}
  have ht {p : Pt} {w : ℝ} (hp : closedCopy w p ∈ S) (n : ℤ × ℤ) :
      closedCopy w (liftPt a b n p) ∈ S := by
    rw [← hper n]
    exact ⟨_,hp,translate_closedCopy _ _ _⟩
  have hc (n : ℤ × ℤ) (p : Pt) (hp : p ∈ C) : liftPt a b n p ∈ C := by
    obtain ⟨w,hw⟩ := hp
    exact ⟨w,ht hw n⟩
  let ω : Pt → ℝ := fun p => if h : p ∈ C then h.choose else 0
  have hω (p : Pt) (hp : p ∈ C) : closedCopy (ω p) p ∈ S := by
    unfold ω
    rw [dite_eq_left hp]
    exact hp.choose_spec
  let φ := fun p => ω (reduced hab p)
  have hh (p : Pt) (hp : p ∈ C) : closedCopy (φ p) p ∈ S := by
    have hg := ht (hω (reduced hab p) (hc _ _ hp)) (cellIndex hab p.asC)
    rw [lift_reduced] at hg
    exact hg
  have clear : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Nonoverlap φ p q := by
    intro p hp q hq hne z hx hy
    have hd : Disjoint (interior (closedCopy (φ p) p)) (interior (closedCopy (φ q) q)) :=
      hs.2 (hh p hp) (hh q hq) (fun e => hne (closedCopy_center e))
    rw [← openCopy_interior,← openCopy_interior] at hd
    exact disjoint_left.mp hd (show z.asC ∈ openCopy (φ p) p from hx) hy
  let A : PlanePacking := ⟨C,φ,clear⟩
  refine ⟨A,a,b,⟨hab,hc,?_⟩,?_⟩
  · intro n p
    exact congrArg ω (reduced_lift hab n p)
  · ext H
    constructor
    · intro hH
      obtain ⟨e,he⟩ := hs.1 H hH
      obtain ⟨p,w,hp⟩ := all_isometries e
      have he' := he.symm.trans hp
      have hc' : p ∈ C := ⟨w,he' ▸ hH⟩
      refine ⟨p,hc',?_⟩
      by_contra hn
      have hd : Disjoint (interior H) (interior (closedCopy (φ p) p)) :=
        hs.2 hH (hh p hc') hn
      rw [he'] at hd
      exact disjoint_left.mp hd (open_at_center _ _) (open_at_center _ _)
    · rintro ⟨p,hp,rfl⟩
      exact hh p hp

end
end Pessimal.Seven

