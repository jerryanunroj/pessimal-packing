module

public import Near.Common
public import Universal.Triangle

@[expose] public section

/- Five rays through each side of an inscribed heptagon. -/
namespace Pessimal.Near
noncomputable section

abbrev Shape := Fin 7 → ℂ
abbrev Heights := Fin 7 → Fin 5 → ℝ

def side (M : Shape) (i : Fin 7) : ℂ := M (i+1) - M i

def base (M : Shape) (i : Fin 7) : ℝ := det (M i) (M (i+1))

def twice (M : Shape) : ℝ := ∑ i, base M i

def mix (a b : ℂ) (t : ℝ) : ℂ := (1-t) • a + t • b

def knot (a b : ℝ) (j : Fin 5) : ℝ :=
  match j with
  | 0 => a
  | 1 => b
  | 2 => 1/2
  | 3 => 1-b
  | 4 => 1-a

def ray (M : Shape) (i : Fin 7) (t : ℝ) : ℂ := mix (M i) (M (i+1)) t

def high (M : Shape) (g : Heights) (i : Fin 7) (j : Fin 5) : ℝ := base M i * g i j

def bonus (M : Shape) (g : Heights) (a b : ℝ) (i : Fin 7) : ℝ :=
  b * (high M g i 0 + high M g i 4) +
  (1/2-a) * (high M g i 1 + high M g i 3) +
  (1-2*b) * high M g i 2

def Ordered (M : Shape) : Prop :=
  ∀ i : Fin 7, 0 < base M i ∧ 0 < det (M i) (M (i+2)) ∧ 0 < det (M i) (M (i+3))

structure Traced (K : Set ℂ) (M : Shape) (a b : ℝ) (g : Heights) : Prop where
  body : Body K
  points : ∀ i, M i ∈ K
  order : Ordered M
  knots : 0 < a ∧ a < b ∧ b < 1/2
  nonneg : ∀ i j, 0 ≤ g i j
  hit : ∀ i j, (1 + g i j) • ray M i (knot a b j) ∈ frontier K

end
end Pessimal.Near
