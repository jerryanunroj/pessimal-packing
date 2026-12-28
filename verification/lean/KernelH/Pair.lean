module

public import KernelH.Penalty
public import Heptagon.Contact

@[expose] public section

/- The normal nearest the center displacement. In coordinates centered
   on the edge direction A and B are the two phases of Heptagon.Apart.
   At a tie either choice of normal gives the same transfer. -/
namespace Heptagon.ShortEdge
noncomputable section
open Real Set

def lo (g : Bool) (z : ℝ) := t*(sg g*z-1)/2
def hi (g : Bool) (z : ℝ) := t*(sg g*z+1)/2

theorem width (g : Bool) (z : ℝ) : hi g z - lo g z = t := by unfold lo hi; ring

theorem cone_size {z : ℝ} (g : Bool) (hz : |z| ≤ 1) :
    -t ≤ lo g z ∧ lo g z ≤ 0 ∧ 0 ≤ hi g z ∧ hi g z ≤ t := by
  have h : |t*(sg g*z)| ≤ t := by
    rw [abs_mul,abs_of_pos t_pos,abs_mul,abs_sg,one_mul]
    exact mul_le_of_le_one_right t_pos.le hz
  unfold lo hi
  rw [abs_le] at h
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

structure Choice where
  g : Bool
  z : ℝ
  e : ℝ

structure Picked (A B : ℝ) (s : Choice) : Prop where
  unit : |s.z| ≤ 1
  phase : Same (t*(1+s.z)) (B-A)
  normal : Same s.e (if s.g then B else A)
  offset : s.e ∈ Icc (lo s.g s.z) (hi s.g s.z)

theorem pick_exists (A B : ℝ) : ∃ s, Picked A B s := by
  obtain ⟨f,hf,fu⟩ := representative (B-A-t)
  let z := f/t
  have hz : |z| ≤ 1 := by
    rw [show z=f/t from rfl,abs_div,abs_of_pos t_pos]
    exact (div_le_one t_pos).mpr fu
  let q := t*(1+z)
  have hq : Same q (B-A) := by
    obtain ⟨k,hk⟩ := hf
    exact ⟨k,by unfold q z; rw [mul_add,mul_div_cancel₀ _ t_pos.ne']; linarith⟩
  obtain ⟨p,hp,hu⟩ := representative (A+q/2)
  rw [abs_le] at hu
  rcases le_total 0 p with he|he
  · refine ⟨⟨false,z,p-q/2⟩,hz,hq,?_,?_⟩
    · simpa using hp.sub (Same.refl (q/2))
    simp only [lo,hi,sg,Bool.false_eq_true,ite_false,mem_Icc,q]
    constructor <;> linarith
  · refine ⟨⟨true,z,p+q/2⟩,hz,hq,?_,?_⟩
    · change Same (p+q/2) B
      have hs : Same (p-q/2) A := by simpa using hp.sub (Same.refl (q/2))
      simpa [show p-q/2+q = p+q/2 by ring] using hs.add hq
    simp only [lo,hi,sg,ite_true,mem_Icc,q]
    constructor <;> linarith

def chosen (A B : ℝ) : Choice := Classical.choose (pick_exists A B)
theorem picked (A B : ℝ) : Picked A B (chosen A B) := Classical.choose_spec (pick_exists A B)

def Choice.flip (s : Choice) : Choice := ⟨!s.g,-s.z,s.e⟩
def Choice.loss (s : Choice) (l : ℝ) := short s.g s.z (l*sin s.e)
def pair (l A B : ℝ) := (chosen A B).loss l

namespace Picked
variable {A B A' B' l : ℝ} {s r : Choice}

theorem lift (h : Picked A B s) (ha : Same A A') (hb : Same B B') : Picked A' B' s := by
  refine ⟨h.unit,h.phase.trans (hb.sub ha),h.normal.trans ?_,h.offset⟩
  split <;> assumption

theorem flip (h : Picked A B s) : Picked B A s.flip := by
  refine ⟨by simpa [Choice.flip] using h.unit,?_,?_,?_⟩
  · obtain ⟨k,hk⟩ := h.phase
    exact ⟨1-k,by simp only [Choice.flip]; push_cast; linarith⟩
  · simp only [Choice.flip]
    rcases Bool.eq_false_or_eq_true s.g with e|e <;> simpa [e] using h.normal
  · simpa [Choice.flip,lo,hi,sg_not] using h.offset

theorem support_minus {z e : ℝ} (h : Picked A B ⟨false,z,e⟩) (ap : Apart l A B) :
    height z ≤ l*cos e := by
  let q := t*(1+z)
  let p := e+q/2
  have hs : Same e A := h.normal
  have ha : Same (p-q/2) A := by simpa [p]
  have hb : Same (p+q/2) B := by
    rw [show p+q/2=e+q by unfold p; ring]
    simpa using hs.add h.phase
  have hu := abs_le.mp h.unit
  have ho := h.offset
  simp only [mem_Icc,lo,hi,sg,Bool.false_eq_true,ite_false] at ho
  have hq : 0 ≤ q ∧ q ≤ 2*t := by
    have he := mul_le_mul_of_nonneg_left hu.2 t_pos.le
    have hf := mul_le_mul_of_nonneg_left hu.1 t_pos.le
    dsimp at he hf
    unfold q
    constructor <;> linarith
  have hp : 0 ≤ p ∧ p ≤ t := by unfold p q; constructor <;> linarith
  have h' := support_pos (ap.lift ha hb) hp.1 hp.2 hq.1 hq.2
  rw [show t-q=-(t*z) by unfold q; ring,cos_neg,show p-q/2=e by unfold p; ring] at h'
  exact h'

theorem support (h : Picked A B s) (ap : Apart l A B) :
    height s.z ≤ l*cos s.e := by
  obtain ⟨g,z,e⟩ := s
  cases g
  · exact h.support_minus ap
  · have ht : Picked B A ⟨false,-z,e⟩ := h.flip
    simpa [height] using ht.support_minus ap.swap

private theorem same_strict {x y : ℝ} (h : Same x y) (hl : y-2*t < x) (hu : x < y+2*t) :
    x = y := by
  obtain ⟨k,hk⟩ := h
  rcases lt_trichotomy k 0 with lo|eq|hi
  · have hm : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hm t_pos.le]
  · simp [eq] at hk
    exact hk
  · have hp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right hp t_pos.le]

private theorem tie {z e d : ℝ} (h : Picked A B ⟨false,z,e⟩) (k : Picked A B ⟨true,z,d⟩) :
    d = -e := by
  have he : Same e A := h.normal
  have hd : Same d B := k.normal
  have hg : Same (d-e) (t*(1+z)) := (hd.sub he).trans h.phase.symm
  have hi := h.offset
  have hj := k.offset
  simp only [lo,ShortEdge.hi,sg,Bool.false_eq_true,ite_true,ite_false,mem_Icc] at hi hj
  by_contra ne
  have heq := same_strict hg (by contrapose! ne; linarith)
    (by linarith [t_pos])
  exact ne (by linarith)

private theorem same_phase (h : Picked A B s) (k : Picked A B r) (eq : s.z = r.z) :
    s.loss l = r.loss l := by
  obtain ⟨g,z,e⟩ := s
  obtain ⟨g',z',e'⟩ := r
  change z = z' at eq
  subst z'
  by_cases eg : g = g'
  · subst g'
    have he : Same e e' := h.normal.trans k.normal.symm
    have ho := h.offset
    have ht := k.offset
    simp only [mem_Icc] at ho ht
    have eq' := same_strict he (by linarith [width g z,t_pos]) (by linarith [width g z,t_pos])
    rw [eq']
  cases g <;> cases g'
  · exact False.elim (eg rfl)
  · have hh := tie h k
    simp only [Choice.loss,hh,sin_neg,mul_neg]
    exact (short_flip false z _).symm
  · have hh := tie k h
    simp only [Choice.loss,hh,sin_neg,mul_neg]
    exact short_flip false z _
  · exact False.elim (eg rfl)

theorem unique (h : Picked A B s) (k : Picked A B r) (l : ℝ) : s.loss l = r.loss l := by
  by_cases he : s.z = r.z
  · exact same_phase h k he
  have hu := h.unit
  have hv := k.unit
  have hg := h.phase.trans k.phase.symm
  have hf : |s.z| = 1 ∧ |r.z| = 1 := by
    rw [abs_le] at hu hv
    have span : t*(1+r.z)-2*t < t*(1+s.z) → t*(1+s.z) < t*(1+r.z)+2*t → False := by
      intro hl hr
      have e := mul_left_cancel₀ t_pos.ne' (same_strict hg hl hr)
      exact he (by linarith)
    by_cases h₁ : r.z - 2 < s.z
    · have e : r.z + 2 ≤ s.z := by
        by_contra! e
        exact span (by linarith [mul_lt_mul_of_pos_left h₁ t_pos])
          (by linarith [mul_lt_mul_of_pos_left e t_pos])
      rw [show s.z = 1 by linarith,show r.z = -1 by linarith]
      norm_num
    rw [show s.z = -1 by linarith,show r.z = 1 by linarith]
    norm_num
  simp [Choice.loss,short,w,hf.1,hf.2]

theorem bound (h : Picked A B s) (ap : Apart l A B) : |s.loss l| ≤ cap l := by
  exact short_cap h.unit (h.support ap) (by
    rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one])

end Picked

theorem pair_rev {A B A' B' : ℝ} (l : ℝ) (hA : Same A' B) (hB : Same B' A) :
    pair l A' B' = -pair l A B := by
  rw [pair,pair,(picked A' B').unique ((picked A B).flip.lift hA.symm hB.symm) l]
  exact short_rev _ _ _

end
end Heptagon.ShortEdge
