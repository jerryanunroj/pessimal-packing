module

public import Heptagon.Flags
public import Heptagon.Border

@[expose] public section

namespace Heptagon
noncomputable section
open Finset
open scoped Classical

def Paired (P : Finset Pt) (h : Heights) (z : Flag) : Prop :=
  ∃ s, Dart P h z.q z.p s

def mate (P : Finset Pt) (h : Heights) (z : Flag) : Flag :=
  if a : Paired P h z then ⟨z.q,z.p,a.choose⟩ else z

def charge (ω : Pt → ℝ) (z : Flag) : ℝ :=
  det z.p z.q / 2 + credit ω z.p z.q z.r

variable {P : Finset Pt} {h : Heights} {n : ℕ} {ω : Pt → ℝ} {z : Flag}

theorem pair_id (g : Generic P h) (hz : z ∈ flags P h) :
    mate P h z ∈ flags P h ∧ mate P h (mate P h z) = z := by
  by_cases a : Paired P h z
  · let w : Flag := ⟨z.q,z.p,a.choose⟩
    have e := mem_flags.mp hz
    have b : Paired P h w := ⟨z.r,e⟩
    have eq : mate P h z = w := by rw [mate,dite_eq_left a]
    rw [eq,mate,dite_eq_left b]
    exact ⟨mem_flags.mpr a.choose_spec,Flag.ext rfl rfl (Dart.unique b.choose_spec e g)⟩
  · simp only [mate,dite_eq_right a,hz,and_self]

theorem pair_charges (F : Framed n ω P) (g : Generic P h) (hz : z ∈ flags P h) :
    charge ω z + charge ω (mate P h z) ≤
      (if ¬Paired P h z then 2*((n:ℝ)+toll) else 0) := by
  have e := mem_flags.mp hz
  by_cases a : Paired P h z
  · rw [mate,dite_eq_left a,ite_eq_right (not_not.mpr a)]
    dsimp only [charge]
    rw [det_rev z.p z.q]
    linarith [e.pair a.choose_spec g ω]
  · rw [mate,dite_eq_right a,ite_eq_left a]
    unfold charge
    rw [(e.border F g a).det_eq]
    have cap : credit ω z.p z.q z.r ≤ toll :=
      credit_cap e.distinct (F.pack _ e.first _ e.second e.distinct)
    linarith

theorem border_count (F : Framed n ω P) (g : Generic P h) :
    ((flags P h).filter (fun z => ¬Paired P h z)).card ≤ 4*(n+1) := by
  apply le_trans _ (fence_card n)
  apply card_le_card_of_injOn Flag.p
  · intro z hz
    obtain ⟨e,a⟩ := mem_filter.mp hz
    exact ((mem_flags.mp e).border F g a).mem F (mem_flags.mp e).first
  · rintro ⟨p,q,r⟩ hz ⟨p',s,t⟩ hw he
    change p = p' at he
    subst p'
    obtain ⟨z,a⟩ := mem_filter.mp hz
    obtain ⟨w,b⟩ := mem_filter.mp hw
    have e : Dart P h p q r := mem_flags.mp z
    have f : Dart P h p s t := mem_flags.mp w
    have eq := (e.border F g a).unique (f.border F g b)
      (F.box q e.second) (F.box s f.second)
    subst s
    exact Flag.ext rfl rfl (e.unique f g)

theorem charge_bound (F : Framed n ω P) (g : Generic P h) :
    ∑ z ∈ flags P h, charge ω z ≤ 4*((n:ℝ)+1)*(n+toll) := by
  have eq : ∑ z ∈ flags P h, charge ω (mate P h z) = ∑ z ∈ flags P h, charge ω z :=
    sum_bij' (fun z _ => mate P h z) (fun z _ => mate P h z)
      (fun _ hz => (pair_id g hz).1) (fun _ hz => (pair_id g hz).1)
      (fun _ hz => (pair_id g hz).2) (fun _ hz => (pair_id g hz).2) (fun _ _ => rfl)
  have up := sum_le_sum (s:=flags P h) (fun _ hz => pair_charges F g hz)
  rw [sum_add_distrib,eq,← sum_filter,sum_const,nsmul_eq_mul] at up
  have count : (((flags P h).filter (fun z => ¬Paired P h z)).card : ℝ) ≤ 4*((n:ℝ)+1) := by
    exact_mod_cast border_count F g
  have hn : 0 ≤ (n:ℝ)+toll := by unfold toll; positivity
  linarith [mul_le_mul_of_nonneg_right count hn]

theorem cost_bound (F : Framed n ω P) (g : Generic P h) :
    ((flags P h).card:ℝ)*critical ≤ 3*(4*((n:ℝ)+1)*(n+toll)) := by
  have one (z : Flag) (hz : z ∈ flags P h) :
      critical ≤ charge ω z + charge ω z.rot + charge ω z.rot.rot := by
    have a := F.score g (mem_flags.mp hz)
    rw [shoelace] at a
    dsimp only [charge,Flag.rot]
    linarith
  have all := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,rotate_sum P h (charge ω),
    rotate_sum P h (fun z => charge ω z.rot),rotate_sum P h (charge ω)] at all
  linarith [charge_bound F g]

end
end Heptagon
