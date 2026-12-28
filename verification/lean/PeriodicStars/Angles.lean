module

public import PeriodicStars.Local

@[expose] public section

/- Sum of the angles of all incident triangles. Cut the argument at
   one outgoing ray. No other incident facet can straddle this ray,
   since its height plane and the plane through the ray would disagree
   on which is lower. Exactly one angle accounts for a full wrap. -/
namespace Pessimal.Averaging.H7
noncomputable section
open Heptagon hiding Family densityOf turn det
open Seven (H copies)
open Real Finset

namespace Winding

variable {P : Finset Pt} {h : Heights} {p q r s u : Pt}

/-- There is no other outgoing edge in the closed cone of an incident
    facet, including on the two boundary rays. -/
theorem no_split (g : Generic P h) (d : Dart P h p q r) (e : Dart P h p s u)
    (hs : 0 ≤ Heptagon.turn p q s) (hr : 0 ≤ Heptagon.turn p s r) :
    s = q ∨ s = r := by
  by_contra! hn
  have key := g.unique p d.first q d.second r d.third s e.second d.ccw
    e.distinct.symm hn.1 hn.2
  obtain ⟨a,b,L,he,_⟩ := e.support
  have eq : excess h p q r s = Heptagon.turn p q r * slack h p a b s -
      Heptagon.turn p s r * slack h p a b q - Heptagon.turn p q s * slack h p a b r := by
    unfold excess slack step Heptagon.turn
    ring
  rw [he,mul_zero] at eq
  apply key
  apply le_antisymm _ (d.lower _ e.second)
  linarith only [eq,mul_nonneg hr (L q d.second),mul_nonneg hs (L r d.third)]

def index (p s q : Pt) := ⌊(arg p q - arg p s)/(2*π)⌋

/-- Counterclockwise angular coordinate with the ray ps at zero. -/
def ray (p s q : Pt) := arg p q - arg p s - index p s q * (2*π)

@[simp] theorem ray_self (p s : Pt) : ray p s s = 0 := by simp [ray,index]

theorem ray_range (p s q : Pt) : 0 ≤ ray p s q ∧ ray p s q < 2*π := by
  have hp : 0 < 2*π := by positivity
  have hl : (index p s q:ℝ) * (2*π) ≤ arg p q - arg p s :=
    (le_div_iff₀ hp).mp (Int.floor_le _)
  have hh : arg p q - arg p s < ((index p s q:ℝ)+1) * (2*π) :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  unfold ray
  constructor <;> linarith only [hl,hh]

theorem ray_cross (s : Pt) (hp : p ≠ q) (hr : p ≠ r) :
    Heptagon.turn p q r = len p q * len p r * sin (ray p s r - ray p s q) := by
  rw [show ray p s r - ray p s q =
      arg p r - arg p q - ((index p s r-index p s q:ℤ):ℝ)*(2*π) by unfold ray; push_cast; ring,
    sin_sub_int_mul_two_pi,sin_sub,Heptagon.turn,(arg_eq hp).1,(arg_eq hp).2,
    (arg_eq hr).1,(arg_eq hr).2]
  ring

private theorem arg_opposite (hne : p ≠ r) :
    ∃ k : ℤ, arg r p + π = arg p r + k*(2*π) := by
  obtain ⟨hx,hy⟩ := arg_eq hne
  obtain ⟨ha,hb⟩ := arg_eq hne.symm
  rw [len_symm r p] at ha hb
  have hc : cos (arg r p + π) = cos (arg p r) := by
    apply mul_left_cancel₀ (len_pos hne).ne'
    rw [cos_add_pi]
    linarith only [ha,hx]
  have hs : sin (arg r p + π) = sin (arg p r) := by
    apply mul_left_cancel₀ (len_pos hne).ne'
    rw [sin_add_pi]
    linarith only [hb,hy]
  have he : cos (arg r p + π - arg p r) = 1 := by
    rw [cos_sub,hc,hs]
    linarith only [sin_sq_add_cos_sq (arg p r)]
  obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp he
  exact ⟨k,by linarith only [hk]⟩

private theorem one_wrap (s : Pt) (ht : 0 < Heptagon.turn p q r) :
    theta r p q = ray p s r - ray p s q ∨
    theta r p q = ray p s r - ray p s q + 2*π := by
  obtain ⟨m,hm⟩ := arg_opposite (turn_ne ht).2.2.symm
  let k := m + shiftIndex r p q + index p s r - index p s q
  have he : theta r p q = ray p s r - ray p s q + k*(2*π) := by
    unfold k theta ray
    push_cast
    linarith only [hm]
  have ha := theta_range (ccw (ccw ht))
  have hq := ray_range p s q
  have hr := ray_range p s r
  have hk : k = 0 ∨ k = 1 := by
    by_contra h
    rcases lt_or_ge k 0 with h₀|h₀
    · have hn : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith only [ha.1,hq.1,hr.2,he,mul_le_mul_of_nonneg_right hn pi_pos.le]
    · have hn : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      linarith only [ha.2,hq.2,hr.1,he,mul_le_mul_of_nonneg_right hn pi_pos.le,pi_pos]
  rcases hk with h|h
  · left; simpa [h] using he
  · right; simpa [h] using he

theorem angle (g : Generic P h) (d : Dart P h p q r) (e : Dart P h p s u) :
    theta r p q = ray p s r - ray p s q + (if r = s then 2*π else 0) := by
  have ha := theta_range d.rot.rot.ccw
  have hq := ray_range p s q
  have hr := ray_range p s r
  rcases one_wrap s d.ccw with h|h
  · have hn : r ≠ s := by
      rintro rfl
      rw [ray_self] at h
      linarith
    rw [ite_eq_right hn,add_zero,h]
  · have lo : π < ray p s q := by linarith only [ha.2,hr.1,h]
    have hi : ray p s r < π := by linarith only [ha.2,hq.2,h]
    have hl : 0 ≤ Heptagon.turn p q s := by
      rw [ray_cross s d.distinct e.distinct,ray_self,zero_sub,sin_neg,← sin_two_pi_sub]
      exact mul_nonneg (mul_nonneg (len_nonneg _ _) (len_nonneg _ _))
        (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hq.2]) (by linarith only [lo]))
    have hu : 0 ≤ Heptagon.turn p s r := by
      rw [ray_cross s e.distinct d.rot.rot.distinct.symm,ray_self,sub_zero]
      exact mul_nonneg (mul_nonneg (len_nonneg _ _) (len_nonneg _ _))
        (sin_nonneg_of_nonneg_of_le_pi hr.1 hi.le)
    have he : r = s := by
      rcases no_split g d e hl hu with he|he
      · rw [he,ray_self] at lo
        exact (lo.not_ge pi_pos.le).elim
      · exact he.symm
    rw [ite_eq_left he,h]

end Winding

namespace Triangulation

variable {A : PlanePacking} {a b : ℂ} {p : Pt}
variable (T : Triangulation A a b)

theorem star_dart {z : Flag} (hz : z ∈ T.star p) :
    Dart (near A p) T.height p z.q z.r := by
  obtain ⟨hd,h⟩ := mem_star.mp hz
  rwa [h] at hd

theorem outgoing_inj (hp : p ∈ A.centers) : Set.InjOn Flag.q (T.star p : Set Flag) := by
  intro z hz w hw he
  have h := T.star_dart hz
  rw [he] at h
  exact Heptagon.Flag.ext ((mem_star.mp hz).2.trans (mem_star.mp hw).2.symm) he
    (h.unique (T.star_dart hw) (T.local_gener p hp))

theorem incoming_inj (hp : p ∈ A.centers) : Set.InjOn Flag.r (T.star p : Set Flag) := by
  intro z hz w hw he
  have h := (T.star_dart hz).rot.rot
  rw [he] at h
  exact Heptagon.Flag.ext ((mem_star.mp hz).2.trans (mem_star.mp hw).2.symm)
    (h.unique (T.star_dart hw).rot.rot (T.local_gener p hp)) he

theorem neighbors (hs : Saturated H (copies A)) (hp : p ∈ A.centers) :
    (T.star p).image Flag.q = (T.star p).image Flag.r := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have d := T.star_dart hz
    obtain ⟨s,he⟩ := d.reverse (T.outside hs hp d.distinct)
    exact mem_image.mpr ⟨⟨p,s,z.q⟩,mem_star.mpr ⟨he.rot,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have d := (T.star_dart hz).rot.rot
    obtain ⟨s,he⟩ := d.reverse (T.inside hs hp d.distinct.symm)
    exact mem_image.mpr ⟨⟨p,z.r,s⟩,mem_star.mpr ⟨he,rfl⟩,rfl⟩

theorem angle_sum (hs : Saturated H (copies A)) (hp : p ∈ A.centers) :
    ∑ z ∈ T.star p, theta z.r z.p z.q = 2*π := by
  obtain ⟨s,u,e⟩ := T.first_dart hs hp
  have hi := T.incoming_inj hp
  have hq := T.outgoing_inj hp
  have hn := T.neighbors hs hp
  let φ := Winding.ray p s
  have hφ : (∑ z ∈ T.star p, φ z.r) = ∑ z ∈ T.star p, φ z.q := by
    rw [← sum_image (f := φ) hi,← sum_image (f := φ) hq,hn]
  have hm : s ∈ (T.star p).image Flag.r := by
    rw [← hn]
    exact mem_image.mpr ⟨⟨p,s,u⟩,mem_star.mpr ⟨e,rfl⟩,rfl⟩
  calc
    _ = ∑ z ∈ T.star p, (φ z.r - φ z.q + (if z.r = s then 2*π else 0)) := by
      apply sum_congr rfl
      intro z hz
      rw [(mem_star.mp hz).2]
      exact Winding.angle (T.local_gener p hp) (T.star_dart hz) e
    _ = 2*π := by
      rw [sum_add_distrib,sum_sub_distrib,hφ,sub_self,zero_add,
        ← sum_image (f := fun x => if x = s then 2*π else 0) hi]
      exact (sum_ite_eq' _ s (fun _ => 2*π)).trans (ite_eq_left hm)

end Triangulation
end
end Pessimal.Averaging.H7
