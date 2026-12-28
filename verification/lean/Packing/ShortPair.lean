module

public import Packing.Star

@[expose] public section

/- A pair of centers closer than 2 must occur as an edge of the auxiliary
finite triangulation. Adjust the support plane at the midpoint by the
difference of the two height errors. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon

private theorem residual {D x y t ep eq es : ℝ} (hD : 3 ≤ D) (hD' : D ≤ 4)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (he : 2*t*D = D+x-y)
    (hp : |ep| < 1/2) (hq : |eq| < 1/2) (hs : |es| < 1/2) :
    0 ≤ x - t*D + es - (1-t)*ep - t*eq := by
  obtain ⟨hp,hp'⟩ := abs_lt.mp hp
  obtain ⟨hq,hq'⟩ := abs_lt.mp hq
  obtain ⟨hs,hs'⟩ := abs_lt.mp hs
  rcases lt_or_ge t 0 with h|h
  · linarith only [hx,hs,mul_le_mul_of_nonneg_left hp'.le (show 0 ≤ 1-t by linarith),
      mul_le_mul_of_nonpos_left hq.le h.le,mul_le_mul_of_nonpos_left hD h.le,h]
  rcases le_or_gt t 1 with h'|h'
  · linarith only [hx,hy,he,hs,hD',
      mul_le_mul_of_nonneg_left hp'.le (sub_nonneg.mpr h'),
      mul_le_mul_of_nonneg_left hq'.le h]
  · linarith only [hy,he,hs,mul_le_mul_of_nonpos_left hp.le (sub_nonpos.mpr h'.le),
      mul_le_mul_of_nonneg_left hq'.le h,mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr h'.le),h']

variable {M : ℕ} {P : Finset Pt} {h : Heights} {A : PlanePacking} {p q r : Pt}

theorem short_support (pack : Packed A.mark P) (g : Generic P h)
    (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) (hd : len p q < 2) :
    ∃ a b, Supports P h p a b ∧ slack h p a b q = 0 := by
  let err := fun z => h z - pointSize z
  let D := d2 p q
  let a := p.x + q.x + (err q - err p)*(q.x-p.x)/D
  let b := p.y + q.y + (err q - err p)*(q.y-p.y)/D
  let t := fun z => inner p q z / D
  have hD : 3 ≤ D := (show 3 ≤ μ by norm_num [μ]).trans (pack.spacing hp hq hne)
  have hD' : D ≤ 4 := by
    have hs := pow_le_pow_left₀ (len_nonneg _ _) hd.le 2
    rw [len_sq] at hs
    exact hs.trans (by norm_num)
  have h0 : 0 < D := by linarith
  have eq (s : Pt) : slack h p a b s =
      d2 p s - t s * D + err s - (1-t s)*err p - t s*err q := by
    unfold slack step t a b
    rw [div_mul_cancel₀ _ h0.ne']
    field_simp
    unfold Heptagon.inner d2 err pointSize
    ring
  have endpoint : slack h p a b q = 0 := by
    rw [eq,show t q = 1 by
      have e : inner p q q = D := by unfold D Heptagon.inner d2; ring
      unfold t; rw [e,div_self h0.ne']]
    unfold D
    ring
  refine ⟨a,b,?_,endpoint⟩
  intro s hs
  by_cases hsp : p = s
  · subst s
    simp [slack,step]
  by_cases hsq : q = s
  · rw [← hsq,endpoint]
  rw [eq]
  have hx := (show 3 ≤ μ by norm_num [μ]).trans (pack.spacing hp hs hsp)
  have hy := (show 3 ≤ μ by norm_num [μ]).trans (pack.spacing hq hs hsq)
  apply residual hD hD' hx hy _ (g.near _ hp) (g.near _ hq) (g.near _ hs)
  rw [mul_assoc,show t s * D = inner p q s by unfold t; rw [div_mul_cancel₀ _ h0.ne']]
  exact inner_sq p q s

theorem short_dart (F : Framed M A.mark P) (g : Generic P h)
    (hp : p ∈ P) (ip : InsideSquare M p) (hq : q ∈ P)
    (hne : p ≠ q) (hd : len p q < 2) : ∃ r, Dart P h p q r := by
  obtain ⟨a,b,L,he⟩ := short_support F.pack g hp hq hne hd
  exact L.face hp hq he (F.right hq hp hne.symm (Or.inr ip))

theorem dart_bounds (F : Framed M A.mark P) (g : Generic P h) (e : Dart P h p q r) :
    len p q ≤ 4 ∧ len q r ≤ 4 ∧ len r p ≤ 4 ∧
      len p q * len q r * len r p ≤ 4 * Heptagon.turn p q r := by
  obtain ⟨C,d⟩ := e.disk g
  obtain ⟨s,hs,hd⟩ := F.cover C (d.center e F)
  have hp := (d.first _ hs).trans hd
  have hq := (d.second _ hs).trans hd
  have hr := (d.third _ hs).trans hd
  exact ⟨disk_diameter hp hq,disk_diameter hq hr,disk_diameter hr hp,d.radius e hp⟩

theorem star_of_tight (F : Framed M A.mark P) (g : Generic P h)
    (hp : p ∈ P) (ip : InsideSquare M p)
    (neighbor : ∀ q ∈ A.centers, len p q < 2 → q ∈ P)
    (tight : ∀ q r, Dart P h p q r → Tight A p q r) :
    Star A p := by
  constructor
  · obtain ⟨q,r,e⟩ := F.star g hp ip
    exact ⟨q,r,tight _ _ e⟩
  · intro q hq hne hd
    obtain ⟨r,e⟩ := short_dart F g hp ip (neighbor q hq hd) hne hd
    exact ⟨r,tight _ _ e⟩

end
end Pessimal.Seven

