module

public import Heptagon.Walls

@[expose] public section

/- Count faces by choosing a generic linear projection. In the star of
   each interior point, a dart crosses from each side to the other.
   Monotonicity of slope along a same-side dart makes this unavoidable. -/
namespace Heptagon
noncomputable section
open Finset

def proj (a : ℝ) (p : Pt) := p.x+a*p.y

def Separates (a : ℝ) (P : Finset Pt) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → proj a p ≠ proj a q

theorem projection (P : Finset Pt) : ∃ a, Separates a P := by
  let bad := (P ×ˢ P).image (fun v => (v.2.x-v.1.x)/(v.1.y-v.2.y))
  obtain ⟨a,ha⟩ := bad.exists_notMem
  refine ⟨a,?_⟩
  intro p hp q hq hn e
  unfold proj at e
  by_cases hy : p.y = q.y
  · rw [hy] at e
    exact hn (Pt.ext (by linarith) hy)
  apply ha
  exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,
    (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by dsimp; linarith)⟩

variable {n : ℕ} {P : Finset Pt} {ω : Pt → ℝ} {h : Heights}
variable {p q r : Pt} {a σ : ℝ}

theorem Dart.advance (e : Dart P h p q r) (F : Framed n ω P)
    (ip : InsideSquare n p) : ∃ s, Dart P h p r s :=
  e.rot.rot.reverse (F.right e.third e.first e.rot.rot.distinct (Or.inr ip))

theorem Framed.crossing (F : Framed n ω P) (ip : InsideSquare n p)
    (sep : Separates a P) (s0 : σ ≠ 0)
    (start : ∃ q r, Dart P h p q r ∧ 0 < σ*(proj a q-proj a p)) :
    ∃ q r, Dart P h p q r ∧ 0 < σ*(proj a q-proj a p) ∧ σ*(proj a r-proj a p) < 0 := by
  classical
  let V := P.filter (fun z => (∃ w, Dart P h p z w) ∧ 0 < σ*(proj a z-proj a p))
  have nv : V.Nonempty := by
    obtain ⟨q,r,e,ne⟩ := start
    exact ⟨q,mem_filter.mpr ⟨e.second,⟨r,e⟩,ne⟩⟩
  let slope := fun z => (σ*(z.y-p.y))/(σ*(proj a z-proj a p))
  obtain ⟨q,hq,maxim⟩ := V.exists_max_image slope nv
  obtain ⟨_,⟨r,e⟩,sp⟩ := mem_filter.mp hq
  refine ⟨q,r,e,sp,?_⟩
  have hn := mul_ne_zero s0 (sub_ne_zero.mpr (sep r e.third p e.first e.rot.rot.distinct))
  by_contra! nonneg
  have sr := lt_of_le_of_ne nonneg hn.symm
  have he := maxim r (mem_filter.mpr ⟨e.third,e.advance F ip,sr⟩)
  apply he.not_gt
  apply (div_lt_div_iff₀ sp sr).mpr
  have pos := mul_pos (sq_pos_of_ne_zero s0) e.ccw
  unfold turn at pos
  unfold proj
  linarith

theorem Framed.cross_both (F : Framed n ω P) (g : Generic P h) (ip : InsideSquare n p)
    (hp : p ∈ P) (sep : Separates a P) (s0 : σ ≠ 0) :
    ∃ q r, Dart P h p q r ∧ 0 < σ*(proj a q-proj a p) ∧ σ*(proj a r-proj a p) < 0 := by
  obtain ⟨q,r,e⟩ := F.star g hp ip
  have hn := mul_ne_zero s0 (sub_ne_zero.mpr (sep q e.second p hp e.distinct.symm))
  apply F.crossing ip sep s0
  rcases lt_or_gt_of_ne hn with k|k
  · have opp : 0 < -σ*(proj a q-proj a p) := by linarith
    obtain ⟨z,w,f,_,out⟩ := F.crossing ip sep (neg_ne_zero.mpr s0) ⟨q,r,e,opp⟩
    obtain ⟨u,hu⟩ := f.advance F ip
    exact ⟨w,u,hu,by linarith⟩
  · exact ⟨q,r,e,k⟩

end
end Heptagon
