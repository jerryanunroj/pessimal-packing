module

public import KernelH.Rigidity
public import KernelH.Counts
public import KernelH.Converse

@[expose] public section

namespace Heptagon
noncomputable section
open ShortEdge

/-- The transfer on the directed side pq of the face pqr. -/
def credit (ω : Pt → ℝ) (p q r : Pt) :=
  transfer (len p q) (len q r) (len r p) (flow ω p q)

theorem transfer_sym (l x y w : ℝ) : transfer l x y w = transfer l y x w := by
  unfold transfer
  rw [add_comm (x^2) (y^2)]

namespace Local

/-- Metric data suffice when a side reaches the cutoff. -/
structure Side where
  len : ℝ
  term : ℝ
  sep : m ≤ len
  bound : len ≤ 4
  paid : |term| ≤ cap len

def adjusted (K : ℝ) (e f g : Side) :=
  K + transfer e.len f.len g.len e.term + transfer f.len g.len e.len f.term +
      transfer g.len e.len f.len g.term

theorem adjusted.rot (K : ℝ) (e f g : Side) :
    adjusted K e f g = adjusted K f g e := by unfold adjusted; ring

theorem adjusted.swap (K : ℝ) (e f g : Side) :
    adjusted K e f g = adjusted K f e g := by
  unfold adjusted
  rw [transfer_sym e.len f.len g.len,transfer_sym f.len g.len e.len,transfer_sym g.len e.len f.len]
  ring

structure Metrics (K : ℝ) (e f g : Side) : Prop where
  pos : 0 ≤ K
  rad : e.len*f.len*g.len ≤ 8*K
  area : heron (g.len^2) (e.len^2) (f.len^2) = 16*K^2

namespace Metrics
variable {K : ℝ} {e f g : Side}
theorem rot (h : Metrics K e f g) : Metrics K f g e := by
  refine ⟨h.pos,by linarith [h.rad],?_⟩
  rw [← h.area]
  unfold heron
  ring

theorem swap (h : Metrics K e f g) : Metrics K f e g := by
  refine ⟨h.pos,by linarith [h.rad],?_⟩
  rw [← h.area]
  unfold heron
  ring

theorem sorted (h : Metrics K e f g) (h1 : e.len ≤ f.len)
    (h2 : f.len ≤ g.len) (hl : cut ≤ g.len) : critical < adjusted K e f g := by
  have met : MetricData e.len f.len g.len K :=
    ⟨e.sep,h1,h2,g.bound,by linarith [h.rad],h.pos,h.area⟩
  rw [adjusted,transfer_sym f.len g.len e.len]
  exact long_triangle met hl (fun _ => e.paid) (fun _ => f.paid)

theorem last (h : Metrics K e f g) (h1 : e.len ≤ g.len) (h2 : f.len ≤ g.len)
    (hl : cut ≤ g.len) : critical < adjusted K e f g := by
  rcases le_total e.len f.len with he|hf
  · exact h.sorted he h2 hl
  · rw [adjusted.swap]
    exact h.swap.sorted hf h1 hl

theorem alternative (h : Metrics K e f g) :
    critical < adjusted K e f g ∨ e.len < cut ∧ f.len < cut ∧ g.len < cut := by
  rcases le_total e.len f.len with l|l
  · rcases le_total f.len g.len with m|m
    · rcases lt_or_ge g.len cut with n|n
      · exact Or.inr ⟨l.trans_lt (m.trans_lt n), m.trans_lt n, n⟩
      · exact Or.inl (h.last (l.trans m) m n)
    · rcases lt_or_ge f.len cut with n|n
      · exact Or.inr ⟨l.trans_lt n,n,m.trans_lt n⟩
      · rw [← adjusted.rot K g e f]
        exact Or.inl (h.rot.rot.last m l n)
  · rcases le_total e.len g.len with m|m
    · rcases lt_or_ge g.len cut with n|n
      · exact Or.inr ⟨m.trans_lt n,l.trans_lt (m.trans_lt n),n⟩
      · exact Or.inl (h.last m (l.trans m) n)
    · rcases lt_or_ge e.len cut with n|n
      · exact Or.inr ⟨n,l.trans_lt n,m.trans_lt n⟩
      · rw [adjusted.rot K e f g]
        exact Or.inl (h.rot.last l m n)
end Metrics

theorem flow_bound {ω : Pt → ℝ} {p q : Pt} (h : p ≠ q) (hs : Nonoverlap ω p q) :
    |flow ω p q| ≤ cap (len p q) := (picked _ _).bound (hs.along h)

def side {ω : Pt → ℝ} {p q : Pt} (h : p ≠ q) (hs : Nonoverlap ω p q)
    (hl : len p q ≤ 4) : Side :=
  ⟨len p q,flow ω p q,(hs.along h).incirc,hl,flow_bound h hs⟩

theorem alternative {ω : Pt → ℝ} {p q r : Pt} (h : 0 < turn p q r)
    (sp : Nonoverlap ω p q) (sq : Nonoverlap ω q r) (sr : Nonoverlap ω r p)
    (lp : len p q ≤ 4) (lq : len q r ≤ 4) (lr : len r p ≤ 4)
    (rad : len p q*len q r*len r p ≤ 4*turn p q r) :
    critical < turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q ∨
    ∃ s : Tri, s.Good (ω p) (ω q) (ω r) ∧ s.X = vec p q ∧ s.Y = vec q r ∧ s.Z = vec r p ∧
      s.score = turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q := by
  obtain ⟨e,f,g⟩ := turn_ne h
  have metric : Metrics (turn p q r/2) (side e sp lp) (side f sq lq) (side g sr lr) := by
    refine ⟨by linarith,?_,?_⟩
    · simp only [side]; linarith
    · simp only [side,len_sq]
      unfold heron d2 turn
      ring
  rcases metric.alternative with large|⟨hp,hq,hr⟩
  · exact Or.inl large
  simp only [side] at hp hq hr
  obtain ⟨F,hF,eF,cF⟩ := Beam.exists_beam e sp hp.le
  obtain ⟨G,hG,eG,cG⟩ := Beam.exists_beam f sq hq.le
  obtain ⟨H,hH,eH,cH⟩ := Beam.exists_beam g sr hr.le
  refine Or.inr ⟨⟨F,G,H,vec p q,vec q r,vec r p⟩,
    ⟨hF,hG,hH,eF,eG,eH,vec_closed p q r,(vec_turn p q r).trans_ge h.le⟩,rfl,rfl,rfl,?_⟩
  simp only [Tri.score,cF,cG,cH,vec_turn,credit,transfer,ite_eq_left hp,ite_eq_left hq,ite_eq_left hr]

end Local

theorem local_cartesian {ω : Pt → ℝ} {p q r : Pt} (h : 0 < turn p q r)
    (sp : Nonoverlap ω p q) (sq : Nonoverlap ω q r) (sr : Nonoverlap ω r p)
    (lp : len p q ≤ 4) (lq : len q r ≤ 4) (lr : len r p ≤ 4)
    (rad : len p q*len q r*len r p ≤ 4*turn p q r) :
    critical ≤ turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q := by
  rcases Local.alternative h sp sq sr lp lq lr rad with strict|⟨_,good,_,_,_,he⟩
  · exact strict.le
  · exact good.lower.trans_eq he

theorem local_marked {ω : Pt → ℝ} {p q r : Pt} (h : 0 < turn p q r)
    (sp : Nonoverlap ω p q) (sq : Nonoverlap ω q r) (sr : Nonoverlap ω r p)
    (lp : len p q ≤ 4) (lq : len q r ≤ 4) (lr : len r p ≤ 4)
    (rad : len p q*len q r*len r p ≤ 4*turn p q r)
    (he : turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q ≤ critical) :
    Marked ω p q r ∨ Marked ω q p r ∨ Marked ω q r p ∨
    Marked ω r q p ∨ Marked ω r p q ∨ Marked ω p r q := by
  rcases Local.alternative h sp sq sr lp lq lr rad with strict|⟨_,good,x,y,z,eq⟩
  · exact (strict.not_ge he).elim
  · exact (good.minimum (eq.trans_le he)).marked x y z

theorem ShortEdge.Free.credit_zero {ω : Pt → ℝ} {p q : Pt} (h : Free ω p q) (r : Pt) :
    credit ω p q r = 0 := by rw [credit,transfer,ite_eq_left h.2.1,h.2.2]

/-- Equality in the local area bound, in every labeling of a direct face. -/
theorem local_equality_iff {ω : Pt → ℝ} {p q r : Pt} (h : 0 < turn p q r)
    (sp : Nonoverlap ω p q) (sq : Nonoverlap ω q r) (sr : Nonoverlap ω r p)
    (lp : len p q ≤ 4) (lq : len q r ≤ 4) (lr : len r p ≤ 4)
    (rad : len p q*len q r*len r p ≤ 4*turn p q r) :
    turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q = critical ↔
    Marked ω p q r ∨ Marked ω q p r ∨ Marked ω q r p ∨
    Marked ω r q p ∨ Marked ω r p q ∨ Marked ω p r q := by
  refine ⟨fun he => local_marked h sp sq sr lp lq lr rad he.le,fun marks => ?_⟩
  have z : Profile ω p q r := by
    rcases marks with u|u|u|u|u|u
    · exact u.profile
    · exact u.profile.swap
    · exact u.profile.rot.rot
    · exact u.profile.swap.rot.rot
    · exact u.profile.rot
    · exact u.profile.swap.rot
  have he := z.area
  rw [abs_of_pos h] at he
  rw [z.a.credit_zero,z.b.credit_zero,z.c.credit_zero,he,critical,add_zero,add_zero,add_zero]

private theorem radius_side {p q r : Pt} (h : 0 < turn p q r)
    (rad : len p q*len q r*len r p ≤ 4*turn p q r) : len r p ≤ 4 := by
  obtain ⟨e,f,_⟩ := turn_ne h
  have hp := mul_pos (len_pos e) (len_pos f)
  have ht := mul_le_of_le_one_right hp.le (Real.sin_le_one (theta p q r))
  rw [sin_theta h] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- Circumradius at most two, written without division, suffices.
    No extra side-length hypotheses are needed. -/
theorem local_area_bound {ω : Pt → ℝ} {p q r : Pt} (h : 0 < turn p q r)
    (sp : Nonoverlap ω p q) (sq : Nonoverlap ω q r) (sr : Nonoverlap ω r p)
    (rad : len p q*len q r*len r p ≤ 4*turn p q r) :
    critical ≤ turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q ∧
    (turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q = critical ↔
      Marked ω p q r ∨ Marked ω q p r ∨ Marked ω q r p ∨
      Marked ω r q p ∨ Marked ω r p q ∨ Marked ω p r q) := by
  have lp := radius_side (ccw h) (by rw [turn_cycle]; linarith)
  have lq := radius_side (ccw (ccw h)) (by rw [turn_cycle,turn_cycle]; linarith)
  have lr := radius_side h rad
  exact ⟨local_cartesian h sp sq sr lp lq lr rad,local_equality_iff h sp sq sr lp lq lr rad⟩

theorem credit_cap {ω : Pt → ℝ} {p q r : Pt} (h : p ≠ q) (hs : Nonoverlap ω p q) :
    credit ω p q r ≤ toll := by
  have hf := Local.flow_bound h hs
  unfold credit transfer
  split
  · apply (le_of_abs_le hf).trans
    exact (min_le_left _ _).trans (by norm_num [toll])
  split
  · norm_num [toll]
  split <;> norm_num [toll]

end
end Heptagon
