module

public import Certificate.Turns

@[expose] public section

/- A version of the finite lemma stated just in terms of real
parameters, closed boxes and real matrices of inequalities. -/
namespace Pessimal.Cert
noncomputable section

/-- The four signs in the turn test at one rectangle. -/
def sideConditions (s r x y a b : ℝ) : Prop :=
  ∀ i j, (s + sign i*x)*(r + sign j*b) ≤ (1/2 + sign i*a)*(s + sign j*y)

/-- Closed ranges of Lemma 12.
The Boolean is true for eight points and false for twelve. Both cases
include the common endpoint D = 2. -/
def parameterRange (oct : Bool) (v : Params) : Prop :=
  (0 ≤ v.y ∧ v.y ≤ v.x ∧ v.x ≤ v.s) ∧ 0 ≤ v.spare oct ∧
    (if oct then
      2 ≤ v.d ∧ v.d ≤ 9/4 ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 0 ∧ v.h = 0
    else
      579/400 ≤ v.d ∧ v.d ≤ 2 ∧ |v.a| ≤ 1/2 ∧ |v.b| ≤ v.r ∧
        |v.c| ≤ 1/2 ∧ |v.h| ≤ v.r ∧
        sideConditions v.s v.r v.x v.y v.a v.b ∧
        sideConditions v.s v.r v.y v.x v.c v.h)

theorem corners_of_bounds {s r x y a b : ℝ} (hx : |x| ≤ s) (hy : |y| ≤ s)
    (ha : |a| ≤ 1/2) (hb : |b| ≤ r) (t : sideConditions s r x y a b) :
    Corners s r x y a b :=
  ⟨hb,fun i j => ⟨signed_nonneg hx i,signed_nonneg hb j,signed_nonneg ha i,
    signed_nonneg hy j,t i j⟩⟩

theorem range_iff {oct : Bool} {v : Params} :
    parameterRange oct v ↔ Feasible oct v ∧ 0 ≤ v.spare oct := by
  constructor
  · rintro ⟨⟨pos,order,span⟩,spare,rest⟩
    refine ⟨?_,spare⟩
    have near : (-1:ℝ) < v.spare oct * (625*(Q:ℝ)*Q) :=
      lt_of_lt_of_le (by norm_num) (mul_nonneg spare (by norm_num [Q]))
    cases oct
    · simp only [Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨hlo,hhi,ha,hb,hc,hh,ht,ht'⟩ := rest
      have hx : |v.x| ≤ v.s := by rw [abs_of_nonneg (pos.trans order)]; exact span
      have hy : |v.y| ≤ v.s := by rw [abs_of_nonneg pos]; exact order.trans span
      exact ⟨hlo,hhi.trans (by norm_num),pos,order,span,near,by simp,
        fun _ => ⟨hhi,ha,hc,corners_of_bounds hx hy ha hb ht,corners_of_bounds hy hx hc hh ht'⟩⟩
    · simp only [↓reduceIte] at rest
      exact ⟨(le_trans (by norm_num : (579:ℝ)/400 ≤ 2) rest.1),rest.2.1,pos,order,span,near,
        fun _ => ⟨rest.1,rest.2.2⟩,by simp⟩
  · rintro ⟨h,spare⟩
    refine ⟨⟨h.pos,h.order,h.span⟩,spare,?_⟩
    split
    · rename_i e
      exact ⟨(h.eight e).1,h.upper,(h.eight e).2⟩
    · rename_i e
      obtain ⟨hi,ha,hc,t,t'⟩ := h.twelve (Bool.eq_false_iff.mpr e)
      exact ⟨h.lower,hi,ha,t.b0,hc,t'.b0,fun i j => (t.turns i j).le,
        fun i j => (t'.turns i j).le⟩

/-- Each row below holds throughout the entire box, for any nonnegative
vector satisfying the chord and individual cap constraints. -/
def Box.hasRows (oct : Bool) (b : Box) : Prop :=
  ∃ (e : ℝ) (N : ℕ) (w v : Fin N → ℝ) (m : Fin N → Fin (nverts oct) → ℝ),
    0 < e ∧ (∀ a, 0 ≤ w a) ∧
    e * Tests.peak (Tests.blend w m) < Tests.dot w v ∧
    ∀ p, b.Holds p → p.spare oct ≤ e ∧
      ∀ d, (scaled p oct d).Legal (nverts oct) →
        ∀ a, v a ≤ Tests.dot (m a) (fun j => d j)

theorem WeightedBox.hasRows {oct : Bool} (u : WeightedBox oct) :
    u.box.hasRows oct :=
  ⟨u.bound,_,u.weights,u.rewards,u.matrix,u.bound_pos,u.weights_nonneg,u.strict_weighted,
    fun _ h => ⟨u.spare_le h,fun _ => u.valid_rows h⟩⟩

/-- A single finite list of closed boxes works for all real points in
the indicated parameter range. Each box has its own strict weighted sum. -/
theorem Verified.closed_coverage (checked : Verified) (oct : Bool) :
    ∃ boxes : List Box, (∀ b ∈ boxes, b.hasRows oct) ∧
      ∀ p, parameterRange oct p → ∃ b ∈ boxes, b.Holds p := by
  obtain ⟨us,h⟩ := checked.finite_coverage oct
  refine ⟨us.map WeightedBox.box,?_,?_⟩
  · intro b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
    exact u.hasRows
  · intro p hp
    obtain ⟨u,hu,hu'⟩ := h p (range_iff.mp hp).1
    exact ⟨u.box,List.mem_map_of_mem hu,hu'⟩

end
end Pessimal.Cert
