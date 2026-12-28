module

public import Tests.Weight
public import Universal.Caps
public import Mathlib.Tactic.FinCases

@[expose] public section

/- The D = 5/3 example. The real offsets are all zero, without imposing
any symmetry on the unknown body. -/
namespace Pessimal.Tests.Example
noncomputable section

def param : Cert.Params := ⟨5/3,0,0,0,0,0,0⟩

def P (i : Fin 12) : ℂ := param.point false i.val

def E : Fin 12 → ℂ := edge P

theorem edge_eq (i : Fin 12) : E i = param.edge false i.val := rfl

theorem spare : param.spare false = 4/45 := by
  norm_num [Cert.Params.spare, Cert.Params.poly,param]

theorem quarter_turn (i : Fin 12) : P (i + 3) = Complex.I * P i := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [P, param, Cert.Params.point, Cert.Params.point12]

def pair (l r : Fin 12) : Pair (Fin 12) := ⟨l,r,2,2,P l,P r⟩

def X : ℂ := ⟨4/3,-4/3⟩
def Y : ℂ := ⟨4/3,4/3⟩

theorem rotate : Y = Complex.I * X := by
  apply Complex.ext <;> norm_num [Y,X]

/-- The data used by each test, including both constants for each sign. -/
structure Data (i k : Fin 12) (x : ℂ) (u v : Pair (Fin 12)) : Prop where
  segment : x = P i + (1 : ℝ) • E i - P k
  width : det x (E i) = 8/9
  opposite : E k = -E i
  plus : u.Fits P E x 1
  minus : v.Fits P E x (-1)
  cplus : u.C E x = 4/9
  cminus : v.C E x = 4/9
  lplus : u.L E x 1 = 14/9
  lminus : v.L E x (-1) = 14/9

theorem first : Data 1 7 X (pair 5 3) (pair 9 11) := by
  constructor
  all_goals try apply Pair.Fits.mk
  all_goals try apply Complex.ext
  all_goals norm_num [Pair.L,Pair.C,pair,det,X,E,edge,P,param,Cert.Params.point,
    Cert.Params.point12,Complex.smul_re,Complex.smul_im]

theorem second : Data 4 10 Y (pair 8 6) (pair 0 2) := by
  constructor
  all_goals try apply Pair.Fits.mk
  all_goals try apply Complex.ext
  all_goals norm_num [Pair.L,Pair.C,pair,det,Y,E,edge,P,param,Cert.Params.point,
    Cert.Params.point12,Complex.smul_re,Complex.smul_im]

variable {K : Set ℂ} {d : Fin 12 → ℝ}

theorem Data.price_eq {i k : Fin 12} {x : ℂ} {u v : Pair (Fin 12)}
    (g : Data i k x u v) :
    price (5/3) (u.C E x + v.C E x) (det x (E i)) = 11/4 := by
  rw [g.cplus,g.cminus,g.width]
  norm_num [price]

theorem Data.test {i k : Fin 12} {x : ℂ} {u v : Pair (Fin 12)}
    (g : Data i k x u v) (hK : Body K) (hc : ChordBound K (5/3))
    (hp : ∀ j, P j ∈ K) (hs : Supports K P E d) :
    2/9 ≤ u.charge d + v.charge d + 11/4 * (d i + d k) := by
  let q : Fin 12 → ℝ := fun j => if j = k then 1 else 0
  have hq (j : Fin 12) : 0 ≤ q j := by by_cases h : j = k <;> simp [q,h]
  have hcone : ∑ j, q j • E j = -E i := by simp [q,ite_smul,g.opposite]
  have hw : 0 < det x (E i) := by rw [g.width]; norm_num
  have h := directional hK hc (by norm_num) hp hs ⟨zero_le_one,le_rfl⟩ g.segment
    hw g.plus g.minus hq hcone
  change 2*(5/3) - (u.L E x 1 + v.L E x (-1)) -
      price (5/3) (u.C E x + v.C E x) (det x (E i)) * (∑ j, q j * gap P E k j) ≤
      u.charge d + v.charge d +
        price (5/3) (u.C E x + v.C E x) (det x (E i)) * (d i + ∑ j, q j * d j) at h
  rw [g.price_eq,g.lplus,g.lminus] at h
  norm_num [q,ite_mul] at h
  exact h

def oddRow (d : Fin 12 → ℝ) : ℝ :=
  2 * (d 3 + d 5 + d 9 + d 11) + 11/4 * (d 1 + d 7)

def evenRow (d : Fin 12 → ℝ) : ℝ :=
  2 * (d 6 + d 8 + d 0 + d 2) + 11/4 * (d 4 + d 10)

/-- The two inequalities, obtained independently from the same K. -/
theorem rows (hK : Body K) (hc : ChordBound K (5/3))
    (hp : ∀ j, P j ∈ K) (hs : Supports K P E d) :
    2/9 ≤ oddRow d ∧ 2/9 ≤ evenRow d := by
  have h := first.test hK hc hp hs
  have h' := second.test hK hc hp hs
  simp only [oddRow,evenRow,pair,Pair.charge] at h h' ⊢
  constructor <;> linarith only [h,h']

/-- The bound (single) on edge i, with the cyclic predecessor and successor. -/
def upper (i : Fin 12) : ℝ :=
  det (E (i-1)) (E i) * det (E i) (E (i+1)) / det (E (i-1)) (E (i+1))

/-- A feasible vector for the first row alone. -/
def trial (j : Fin 12) : ℝ := if j = 1 ∨ j = 7 then 4/99 else 0

def oddTotal (d : Fin 12 → ℝ) : ℝ := d 1 + d 3 + d 5 + d 7 + d 9 + d 11

def evenTotal (d : Fin 12 → ℝ) : ℝ := d 0 + d 2 + d 4 + d 6 + d 8 + d 10

theorem sum_split (d : Fin 12 → ℝ) :
    ∑ j, d j = oddTotal d + evenTotal d := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + (d 5 + (d 6 + (d 7 +
    (d 8 + (d 9 + (d 10 + d 11)))))))))) = _
  unfold oddTotal evenTotal
  ring

theorem trial_bounds (i : Fin 12) :
    0 < det (E (i-1)) (E (i+1)) ∧ 0 ≤ trial i ∧ trial i ≤ upper i := by
  fin_cases i <;>
    norm_num [trial,upper,det,E,edge,P,param,Cert.Params.point,Cert.Params.point12]

theorem one_feasible :
    (∀ j, 0 ≤ trial j ∧ trial j ≤ upper j) ∧ upper 1 = 1/18 ∧ upper 7 = 1/18 ∧
    (∑ j, trial j) = 8/99 ∧ (∑ j, trial j) < 4/45 ∧
      oddRow trial = 2/9 ∧ evenRow trial = 0 := by
  refine ⟨fun j => (trial_bounds j).2,?_,?_,?_⟩
  · norm_num [upper,det,E,edge,P,param,Cert.Params.point,Cert.Params.point12]
  · norm_num [upper,det,E,edge,P,param,Cert.Params.point,Cert.Params.point12]
  · rw [sum_split]
    norm_num [oddTotal,evenTotal,oddRow,evenRow,trial]

theorem two_required (hd : ∀ j, 0 ≤ d j) (hodd : 2/9 ≤ oddRow d)
    (heven : 2/9 ≤ evenRow d) :
    8/99 ≤ oddTotal d ∧ 8/99 ≤ evenTotal d ∧ 16/99 ≤ ∑ j, d j := by
  unfold oddRow at hodd
  unfold evenRow at heven
  have ho : 8/99 ≤ oddTotal d := by
    unfold oddTotal
    linarith only [hodd,hd 3,hd 5,hd 9,hd 11]
  have he : 8/99 ≤ evenTotal d := by
    unfold evenTotal
    linarith only [heven,hd 6,hd 8,hd 0,hd 2]
  exact ⟨ho,he,by rw [sum_split]; linarith only [ho,he]⟩

theorem share : (8 : ℝ)/99 = 10/11 * (4/45) ∧ (4 : ℝ)/45 < 16/99 := by norm_num

theorem two_exclude (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ 4/45)
    (hodd : 2/9 ≤ oddRow d) (heven : 2/9 ≤ evenRow d) : False :=
  share.2.not_ge ((two_required hd hodd heven).2.2.trans hs)

/-- The contradiction for the marked twelve-vertex configuration uses
only its cap estimate and the two tests above. -/
theorem impossible (h : Cert.Marked K false param)
    (small : area K < 44/25 * param.d) : False := by
  obtain ⟨d,hd,hs,_,he⟩ := h.caps
  let c : Fin 12 → ℝ := fun j => d j.val
  have hc : Supports K P E c := fun j => hs j.val j.isLt
  have hp (j : Fin 12) : P j ∈ K :=
    h.body.compact.isClosed.frontier_subset (h.vertex j.val j.isLt)
  have hb : ∑ j, c j ≤ 4/45 := by
    dsimp only [c]
    rw [Fin.sum_univ_eq_sum_range,← spare]
    unfold Cert.Params.spare
    change (∑ i ∈ Finset.range 12, d i) + param.poly false ≤ 2 * area K at he
    linarith only [he,small]
  obtain ⟨ho,hv⟩ := rows h.body h.chord hp hc
  exact two_exclude (fun j => hd j.val j.isLt) hb ho hv

end
end Pessimal.Tests.Example
