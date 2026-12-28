module

public import Heptagon.ShortTriples

@[expose] public section

/- In the short contact problem the angle opposite the first
   directed edge is the Euclidean angle at the third center.
   Its offset correction is literally the angle between the
   second normal and the negative of the third normal. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set

def oppositeAngle (A B C : Set ℂ) :=
  EuclideanGeometry.angle (center B) (center C) (center A)

def alpha (A B C : Set ℂ) (b c : Choice) : ℝ :=
  oppositeAngle A B C - b.e + c.e

def entry (A B C : Set ℂ) (a b c : Choice) : Pose :=
  ⟨a.g,a.z,alpha A B C b c / t⟩

def shifted (a : Choice) : ℝ := a.e/t-sg a.g*a.z/2

variable {A B C : Set ℂ} {a b c : Choice}

private theorem angle_eq {p q r : Pt} (h : 0 < Heptagon.turn p q r) :
    EuclideanGeometry.angle p.asC q.asC r.asC = theta p q r := by
  have he := norm_sub_sq_real (p.asC-q.asC) (r.asC-q.asC)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    squared,squared,squared] at he
  have hi : Inner.inner ℝ (p.asC-q.asC) (r.asC-q.asC) = Heptagon.inner q p r := by
    unfold d2 at he
    unfold Heptagon.inner
    linarith only [he]
  change arccos (Inner.inner ℝ (p.asC-q.asC) (r.asC-q.asC) /
    (‖p.asC-q.asC‖ * ‖r.asC-q.asC‖)) = _
  obtain ⟨hp,hq,_⟩ := turn_ne h
  have hl := mul_pos (len_pos hp) (len_pos hq)
  have hr := theta_range h
  rw [hi,← cos_theta h,← dist_eq_norm,← dist_eq_norm,dist_comm r.asC q.asC,distance,distance,
    mul_div_cancel_left₀ _ hl.ne',arccos_cos hr.1.le hr.2.le]

theorem DirectTriple.angle_eq (h : DirectTriple A B C) :
    oppositeAngle A B C = theta (point B) (point C) (point A) :=
  Three.angle_eq (Heptagon.ccw h.direct)

private theorem normal_eq (hne : point A ≠ point B) (ε : ℝ) :
    normal A B ε = unit (Heptagon.arg (point A) (point B)-ε) := by
  have hn := (len_pos hne).ne'
  have hl : len (point A) (point B) = ‖edge A B‖ := by
    rw [← length_eq,length,edge,dist_comm,dist_eq_norm]
  obtain ⟨hx,hy⟩ := arg_eq hne
  have hc : cos (direction A B) = cos (Heptagon.arg (point A) (point B)) := by
    apply mul_left_cancel₀ hn
    rw [← hx,hl,direction,Complex.norm_mul_cos_arg]
    rfl
  have hs : sin (direction A B) = sin (Heptagon.arg (point A) (point B)) := by
    apply mul_left_cancel₀ hn
    rw [← hy,hl,direction,Complex.norm_mul_sin_arg]
    rfl
  apply Complex.ext <;> simp only [normal,unit,cos_sub,sin_sub,hc,hs]

private theorem unit_angle (φ ψ : ℝ) :
    EuclideanGeometry.angle (unit φ) 0 (-unit ψ) = arccos (-cos (ψ-φ)) := by
  change arccos (Inner.inner ℝ (unit φ - 0) (-unit ψ - 0) /
    (‖unit φ - 0‖ * ‖-unit ψ - 0‖)) = _
  rw [sub_zero,sub_zero,norm_neg,unit_norm,unit_norm,one_mul,div_one]
  congr 1
  have he := norm_sub_sq_real (unit φ) (-unit ψ)
  rw [norm_neg,unit_norm,unit_norm,Complex.sq_norm,Complex.normSq_apply] at he
  simp only [unit,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im] at he
  rw [cos_sub]
  unfold unit
  linarith only [he,sin_sq_add_cos_sq φ,sin_sq_add_cos_sq ψ]

theorem DirectTriple.normal_angle (h : DirectTriple A B C) (b c : Choice)
    (hα : 0 ≤ alpha A B C b c ∧ alpha A B C b c ≤ π) :
    EuclideanGeometry.angle (normal B C b.e) 0 (-normal C A c.e) = alpha A B C b c := by
  rw [normal_eq (centers_ne h.second h.third h.bc),normal_eq (centers_ne h.third h.first h.ca),
    unit_angle]
  have he : cos (alpha A B C b c) =
      -cos ((Heptagon.arg (point C) (point A)-c.e)-(Heptagon.arg (point B) (point C)-b.e)) := by
    rw [alpha,h.angle_eq,theta]
    rw [show Heptagon.arg (point B) (point C)+π-Heptagon.arg (point C) (point A)+
          shiftIndex (point B) (point C) (point A)*(2*π)-b.e+c.e =
        π-((Heptagon.arg (point C) (point A)-c.e)-(Heptagon.arg (point B) (point C)-b.e))+
          shiftIndex (point B) (point C) (point A)*(2*π) by ring,
        cos_add_int_mul_two_pi,cos_pi_sub]
  rw [← he,arccos_cos hα.1 hα.2]

theorem Selection.eps_bound {g : Bool} {z ε : ℝ} (h : Selection A B g z ε)
    (ha : UnitCopy A) (hb : UnitCopy B) : |ε| ≤ t := by
  have ho : ε ∈ Icc (lo g z) (hi g z) := (admissible_iff.mp ((selection_iff ha hb).mp h)).offset
  have hs := cone_size g h.range
  exact abs_le.mpr ⟨hs.1.trans ho.1,ho.2.trans hs.2.2.2⟩

theorem ContactTriple.angle_limits (h : ContactTriple A B C) :
    2 < oppositeAngle A B C / t ∧ oppositeAngle A B C / t < 3 := by
  obtain ⟨a,b,c,s⟩ := h.toDirectTriple.choices
  have good := (h.short.good s).1
  have small : mag (displacement B C) < large := by
    rw [displacement,mag_vec,← length_eq]
    exact (length_of_meet h.second h.third h.meet₁).trans_lt (by norm_num [large])
  have ht : 0 < Heptagon.turn (point B) (point C) (point A) := Heptagon.ccw h.direct
  have la : dot (displacement B C) (displacement C A) =
      -(mag (displacement B C)*mag (displacement C A)*cos (oppositeAngle A B C)) := by
    rw [displacement,displacement,mag_vec,mag_vec,h.toDirectTriple.angle_eq,cos_theta ht]
    simp only [dot,vec,Heptagon.inner]
    ring
  have lim := good.angle_limits_of_small (.inl small)
    ⟨EuclideanGeometry.angle_nonneg _ _ _,EuclideanGeometry.angle_le_pi _ _ _⟩ la
  exact ⟨(lt_div_iff₀ t_pos).mpr lim.1,(div_lt_iff₀ t_pos).mpr
    (lim.2.trans (by linarith [t_pos]))⟩

theorem ContactTriple.normal_limits (h : ContactTriple A B C) (s : Choices A B C a b c) :
    0 < alpha A B C b c ∧ alpha A B C b c < π := by
  have lo := (lt_div_iff₀ t_pos).mp h.angle_limits.1
  have hi := (div_lt_iff₀ t_pos).mp h.angle_limits.2
  have hb := abs_le.mp (s.bc.eps_bound h.second h.third)
  have hc := abs_le.mp (s.ca.eps_bound h.third h.first)
  unfold alpha
  constructor <;> linarith [t_pos,t_seven]

end
end Pessimal.Seven.Three
