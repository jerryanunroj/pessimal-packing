module

public import Heptagon.ContactMinimum
public import Heptagon.ContactAngles
public import KernelH.ContactPatterns

@[expose] public section

/- The contact classification with no score or extremality
   hypothesis. All admissible choices of normal and phase are
   allowed, even at ties and endpoints. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

/-- Data at the first edge and the opposite corner. Labels include
    both the phase formula and the parity condition. -/
structure ContactEntry (A B C : Set ℂ) (a b c : Choice) (i : ℤ) : Prop where
  length_bounds : m ≤ length A B ∧ length A B ≤ 2
  contact : normalProjection A B a.e = u+cos (t*a.z)
  triangle_angle : 2 < oppositeAngle A B C/t ∧ oppositeAngle A B C/t < 3
  normal_angle : 0 < alpha A B C b c ∧ alpha A B C b c < π
  geometric : EuclideanGeometry.angle (normal B C b.e) 0 (-normal C A c.e) = alpha A B C b c
  label : Label (entry A B C a b c) (entry B C A b c a) (entry C A B c a b) i
  split : oppositeAngle A B C/t = i+(b.z+c.z)/2+shifted b-shifted c

/-- The two angle formulas, phase sums, nine possibilities up to
    cyclic permutation and reflection, and the sign restrictions on
    the original labels (before either symmetry is applied). -/
structure ContactTable (A B C : Set ℂ) (a b c : Choice) (i j k : ℤ) : Prop where
  first : ContactEntry A B C a b c i
  second : ContactEntry B C A b c a j
  third : ContactEntry C A B c a b k
  angles : alpha A B C b c + alpha B C A c a + alpha C A B a b = π
  pattern : Pattern (entry A B C a b c) (entry B C A b c a) (entry C A B c a b) i j k
  labels : (i:ℝ)+j+k = 7-(a.z+b.z+c.z)
  limits : 1 ≤ i ∧ i ≤ 4 ∧ 1 ≤ j ∧ j ≤ 4 ∧ 1 ≤ k ∧ k ≤ 4
  list : Nine (entry A B C a b c) (entry B C A b c a) (entry C A B c a b) i j k
  negative : a.z+b.z+c.z = -2 → (a.z ≤ 0 ∧ 2 ≤ i) ∧ (b.z ≤ 0 ∧ 2 ≤ j) ∧ (c.z ≤ 0 ∧ 2 ≤ k)
  signs : a.z+b.z+c.z = 0 →
    ((i=1 → a.z < 0) ∧ (i=4 → 0 < a.z)) ∧
    ((j=1 → b.z < 0) ∧ (j=4 → 0 < b.z)) ∧
    ((k=1 → c.z < 0) ∧ (k=4 → 0 < c.z))
  positive : a.z+b.z+c.z = 2 → (0 ≤ a.z ∧ i ≤ 3) ∧ (0 ≤ b.z ∧ j ≤ 3) ∧ (0 ≤ c.z ∧ k ≤ 3)

variable {A B C : Set ℂ} {a b c : Choice}

theorem ContactTriple.corner (h : ContactTriple A B C) (s : Choices A B C a b c) :
    ∃ i : ℤ, ContactEntry A B C a b c i := by
  have good := (h.short.good s).1
  have hs := h.normal_limits s
  have ht := h.angle_limits
  have he : t * (alpha A B C b c / t) =
      (Heptagon.arg (point B) (point C)-b.e)+π-(Heptagon.arg (point C) (point A)-c.e)+
        shiftIndex (point B) (point C) (point A)*(2*π) := by
    rw [mul_div_cancel₀ _ t_pos.ne',alpha,h.toDirectTriple.angle_eq,theta]
    ring
  obtain ⟨i,form,parity⟩ := Tri.label_formula good
    (normal_lift h.second h.third h.bc s.bc) (normal_lift h.third h.first h.ca s.ca) he
  change alpha A B C b c / t = i+(if b.g then 0 else b.z)+(if c.g then c.z else 0) at form
  have split : oppositeAngle A B C/t = i+(b.z+c.z)/2+shifted b-shifted c := by
    rw [alpha,add_div,sub_div] at form
    cases hb : b.g <;> cases hc : c.g <;>
      simp [hb,hc,shifted,sg] at form ⊢ <;> linarith
  have hl : m ≤ length A B := by
    rw [length_eq,← mag_vec]
    exact (Beam.lengths good.first good.fst).1
  refine ⟨i,⟨⟨hl,length_of_meet h.first h.second h.meet₀⟩,
    (s.ab.contact_iff h.first h.second h.ab h.short.fst).mp h.meet₀,ht,hs,
    h.toDirectTriple.normal_angle b c ⟨hs.1.le,hs.2.le⟩,?_,split⟩⟩
  have hb : |shifted b| ≤ 1/2 := s.bc.offset
  have hc : |shifted c| ≤ 1/2 := s.ca.offset
  refine ⟨s.ab.range,div_pos hs.1 t_pos,form,parity,?_,?_⟩
  all_goals simp only [entry]; linarith [abs_le.mp hb,abs_le.mp hc]

theorem DirectTriple.alpha_sum (h : DirectTriple A B C) (a b c : Choice) :
    alpha A B C b c + alpha B C A c a + alpha C A B a b = π := by
  simp only [alpha,h.angle_eq,h.rot.angle_eq,h.rot.rot.angle_eq]
  linarith only [theta_sum (p:=point B) (q:=point C) (r:=point A) (Heptagon.ccw h.direct)]

private theorem phase_sum (h : DirectTriple A B C) (s : Choices A B C a b c) :
    ∃ m : ℤ, a.z+b.z+c.z = 2*(m:ℝ) := by
  obtain ⟨i,hi⟩ := ((selection_iff h.first h.second).mp s.ab).phase
  obtain ⟨j,hj⟩ := ((selection_iff h.second h.third).mp s.bc).phase
  obtain ⟨k,hk⟩ := ((selection_iff h.third h.first).mp s.ca).phase
  refine ⟨i+j+k,?_⟩
  apply mul_left_cancel₀ t_pos.ne'
  push_cast
  linarith

/-- The contact-pattern lemma, for arbitrary choices of the three
    normals on any counterclockwise triple of touching heptagons. -/
theorem ContactTriple.patterns (h : ContactTriple A B C) (s : Choices A B C a b c) :
    ∃ i j k, ContactTable A B C a b c i j k := by
  obtain ⟨i,hx⟩ := h.corner s
  obtain ⟨j,hy⟩ := h.rot.corner s.rot
  obtain ⟨k,hz⟩ := h.rot.rot.corner s.rot.rot
  have angle := h.toDirectTriple.alpha_sum a b c
  have pat : Pattern (entry A B C a b c) (entry B C A b c a) (entry C A B c a b) i j k := by
    refine ⟨hx.label,hy.label,hz.label,?_,phase_sum h.toDirectTriple s⟩
    simp only [entry,← add_div,angle]
    exact (div_eq_iff t_pos.ne').mpr t_seven.symm
  refine ⟨i,j,k,hx,hy,hz,angle,pat,?_,pat.limits,pat.nine,?_,pat.signs,?_⟩
  · have he : a.z+b.z+c.z = 7-i-j-k := pat.sum_phases.1
    linarith
  · intro hn
    exact ⟨pat.negative_row hn,pat.rot.negative_row (by simp only [entry]; linarith),
      pat.rot.rot.negative_row (by simp only [entry]; linarith)⟩
  · intro hp
    exact ⟨pat.positive_row hp,pat.rot.positive_row (by simp only [entry]; linarith),
      pat.rot.rot.positive_row (by simp only [entry]; linarith)⟩

/-- An unmarked triple needs no supplied angular data. -/
theorem ContactTriple.classification (h : ContactTriple A B C) :
    ∃ a b c, Choices A B C a b c ∧ ∃ i j k, ContactTable A B C a b c i j k := by
  obtain ⟨a,b,c,s⟩ := h.toDirectTriple.choices
  exact ⟨a,b,c,s,h.patterns s⟩

end
end Pessimal.Seven.Three
