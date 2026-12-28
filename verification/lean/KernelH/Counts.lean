module

public import KernelH.Coefficients

@[expose] public section

namespace Heptagon.ShortEdge.Table
noncomputable section
open Coeff

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def p333 := [t333_0].flatMap (entries 28500)
def p243 := [t243_0].flatMap (entries 24800)
def p423 := [t423_0].flatMap (entries 28500)
def p133 := [t133_0,t133_1,t133_2].flatMap (entries 24800)
def p223 := [t223_0,t223_1,t223_2,t223_3,t223_4,t223_5].flatMap (entries 3000)
def p241 := [t241_0,t241_1].flatMap (entries 37400)
def p421 := [t421_0,t421_1].flatMap (entries 29500)
def p113 := [t113_0].flatMap (entries 29500)
def p221 := [t221_0].flatMap (entries 6000)
def cases87 := p333 ++ p243 ++ p423 ++ p133 ++ p223 ++ p241 ++ p421 ++ p113 ++ p221

def zeroes (l : List Entry) := (l.map fun e => indices.countP e.zero).sum
def counts (l : List Entry) := (l.length,zeroes l)
def flags (l : List Entry) := l.flatMap fun e => indices.map e.zero

theorem by_pattern :
    counts p333 = (8,12) ∧ counts p243 = (1,0) ∧ counts p423 = (8,12) ∧
    counts p133 = (8,5) ∧ counts p223 = (48,32) ∧ counts p241 = (2,0) ∧
    counts p421 = (6,5) ∧ counts p113 = (2,1) ∧ counts p221 = (4,4) := by decide +kernel

theorem total : cases87.length = 87 ∧ (flags cases87).length = 3132 ∧
    (flags cases87).count true = 71 ∧ (flags cases87).count false = 3061 := by decide +kernel

theorem checked : cases87.all Entry.check = true := by decide +kernel

def values (l : List Entry) (a : Entry → ℕ → ℝ) :=
  l.flatMap fun e => indices.map (a e)

private theorem lengths (l : List Entry) (a : Entry → ℕ → ℝ) :
    (values l a).length = (flags l).length := by
  simp only [values,flags,List.length_flatMap,List.length_map]

private theorem tally {l : List Entry} {a : Entry → ℕ → ℝ} {b : Bool} {p : ℝ → Bool}
    (h : ∀ e ∈ l, ∀ i ∈ indices, p (a e i) = true ↔ e.zero i = b) :
    (values l a).countP p = (flags l).count b := by
  induction l with
  | nil => simp [values,flags]
  | cons e es ih =>
    have hh := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    unfold values flags at hh ⊢
    rw [List.flatMap_cons,List.flatMap_cons,List.countP_append,List.count_append,hh]
    congr 1
    rw [List.count_eq_countP,List.countP_map,List.countP_map]
    apply List.countP_congr
    intro i hi
    simp only [Function.comp_apply,beq_iff_eq]
    exact h e List.mem_cons_self i hi

/-- The 87 polynomials have 3132 ordinary coefficients. Every zero is
    at a model vertex, and every positive coefficient exceeds 0.030.
    The stronger lower bounds specific to each row are in expands. -/
theorem coefficient_calculation :
    cases87.length = 87 ∧
    ∃ a : Entry → ℕ → ℝ,
      (∀ e ∈ cases87, e.expands (a e)) ∧
      (values cases87 a).length = 3132 ∧
      (values cases87 a).countP (fun x => x = 0) = 71 ∧
      (values cases87 a).countP (fun x => 3/100 < x) = 3061 := by
  classical
  have hv : ∀ e ∈ cases87, ∃ a, e.expands a :=
    fun _ h => Entry.sound (List.all_eq_true.mp checked _ h)
  let a : Entry → ℕ → ℝ := fun e =>
    if h : e ∈ cases87 then Classical.choose (hv e h) else fun _ => 0
  have ha (e : Entry) (h : e ∈ cases87) : e.expands (a e) := by
    dsimp only [a]
    rw [dite_eq_left h]
    exact Classical.choose_spec (hv e h)
  refine ⟨total.1,a,ha,(lengths _ _).trans total.2.1,
    Eq.trans (tally ?_) total.2.2.1,Eq.trans (tally ?_) total.2.2.2⟩
  all_goals
    intro e he i hi
    have hs := (ha e he).2.2.2 i hi
    cases eq : e.zero i <;> simp [eq] at hs ⊢ <;> linarith

/-- One row of Table 2. The counts and the strict lower bound concern
the real coefficients in the expansion, with repeated entries retained. -/
def PrintedRow (a : Entry → ℕ → ℝ) (l : List Entry) (n z : ℕ) (b : ℝ) : Prop :=
  l.length = n ∧ (values l a).length = 36*n ∧
  (values l a).countP (fun x => x = 0) = z ∧
  ∀ e ∈ l, e.expands (a e) ∧ ∀ i ∈ indices,
    (a e i = 0 ∧ e.identified i) ∨ b < a e i

private theorem printed {l : List Entry} {a : Entry → ℕ → ℝ} {n z : ℕ} {d : ℝ} (b : ℕ)
    (ha : ∀ e ∈ l, e.expands (a e))
    (ht : l.length = n ∧ (flags l).length = 36*n ∧ (flags l).count true = z ∧
      l.all (fun e => e.cutoff == b) = true)
    (hd : d = b/100000 := by norm_num) : PrintedRow a l n z d := by
  rw [hd]
  obtain ⟨hn,hf,hz,hb⟩ := ht
  refine ⟨hn,(lengths l a).trans hf,(tally ?_).trans hz,fun e he => ⟨ha e he,?_⟩⟩
  · intro e he i hi
    have h := (ha e he).2.2.2 i hi
    cases eq : e.zero i <;> simp [eq] at h ⊢ <;> linarith
  · intro i hi
    have h := (ha e he).2.2.2 i hi
    rw [← (beq_iff_eq.mp (List.all_eq_true.mp hb e he) : e.cutoff = b)]
    split at h
    · exact .inl h
    · exact .inr h.1

/-- The nine rows in order, using one family of polynomial expansions. -/
theorem table_two :
    ∃ a, PrintedRow a p333 8 12 (285/1000) ∧ PrintedRow a p243 1 0 (248/1000) ∧
      PrintedRow a p423 8 12 (285/1000) ∧ PrintedRow a p133 8 5 (248/1000) ∧
      PrintedRow a p223 48 32 (30/1000) ∧ PrintedRow a p241 2 0 (374/1000) ∧
      PrintedRow a p421 6 5 (295/1000) ∧ PrintedRow a p113 2 1 (295/1000) ∧
      PrintedRow a p221 4 4 (60/1000) := by
  obtain ⟨_,a,ha,_⟩ := coefficient_calculation
  simp only [cases87,List.forall_mem_append] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := ha
  exact ⟨a,
    printed 28500 h₁ (by decide +kernel),
    printed 24800 h₂ (by decide +kernel),
    printed 28500 h₃ (by decide +kernel),
    printed 24800 h₄ (by decide +kernel),
    printed 3000 h₅ (by decide +kernel),
    printed 37400 h₆ (by decide +kernel),
    printed 29500 h₇ (by decide +kernel),
    printed 29500 h₈ (by decide +kernel),
    printed 6000 h₉ (by decide +kernel)⟩

/-- The starred example in the table has digit one (the monomial ac⁶)
    between 0.03008 and 0.03009. -/
def starred : Entry :=
  ⟨⟨t223_0.a,true⟩,⟨t223_0.b,true⟩,⟨t223_0.c,true⟩,3000⟩

theorem starred_example :
    ∃ a, starred.expands a ∧ 3008/100000 < a 1 ∧ a 1 < 3009/100000 := by
  obtain ⟨a,ha⟩ := Entry.sound (e:=starred) (by decide +kernel)
  have near := ha.2.2.1 1
  exact ⟨a,ha,near.lower (b:=3008) (by decide +kernel),
    near.upper (b:=3009) (by decide +kernel)⟩

end
end Heptagon.ShortEdge.Table
