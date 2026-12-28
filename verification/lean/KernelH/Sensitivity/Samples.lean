module

public import KernelH.Sensitivity.Cancellation

@[expose] public section

/- Signed coefficient enclosures for the five samples. The outer
comparisons use integers in millionths. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Coeff Table

def asForm (s : Expr 7) : Form := fun x y z => s.eval x y z

def quarter (t : Tile) : Expr 7 := Line.poly ⟨t.a,true⟩ ⟨t.b,true⟩ ⟨t.c,true⟩

def starA : Line := ⟨t223_0.a,true⟩
def starB (k : ℕ) : Line := ⟨{ t223_0.b with a := { t223_0.b.a with r := k } },true⟩
def starC : Line := ⟨t223_0.c,false⟩

/-- The middle node's stored value k represents twice the slope
parameter at the center, so k = 2,1,0 correspond to μ = 0,1/2,1. -/
def sample (k : ℕ) : Expr 7 := Line.poly starA (starB k) starC
theorem sample_half :
    sample 1 = Line.poly ⟨t223_0.a,true⟩ ⟨t223_0.b,true⟩ ⟨t223_0.c,false⟩ := rfl

private def inside (s : Packet) (i : ℕ) (l u : ℤ) : Bool :=
  let p := (Packet.digit s.p i : ℤ) - (Packet.digit s.n i : ℤ)
  let e := (Packet.digit s.e i : ℤ)
  let t := (Coeff.scale : ℤ)^s.w
  s.bound < B && l*t < 1000000*(p-e) && 1000000*(p+e) < u*t

def Bounds (v : ℝ) (l u : ℤ) := (l:ℝ)/1000000 < v ∧ v < (u:ℝ)/1000000

private theorem inside_sound_raw {s : Expr 7} {i : ℕ} {l u : ℤ} (h : inside s.pack i l u = true) :
    Bounds (coeff (asForm s) i) l u := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : s.pack.Near i (coeff (asForm s) i) := (of_packet s).2 h.1.1 i
  have lo := (Int.cast_lt (R:=ℝ)).mpr h.1.2
  have up := (Int.cast_lt (R:=ℝ)).mpr h.2
  push_cast at lo up
  have pos : 0 < (Coeff.scale:ℝ) := by unfold Coeff.scale; positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ (pow_pos pos s.pack.w).le
    linarith only [lo,(abs_le.mp hi).1]
  · apply lt_of_mul_lt_mul_right _ (pow_pos pos s.pack.w).le
    linarith only [up,(abs_le.mp hi).2]

private theorem inside_sound {s : Expr 7} {i : ℕ} {l u : ℤ}
    (h : inside (tighten s).pack i l u = true) :
    Bounds (coeff (asForm s) i) l u := by
  have he : asForm (tighten s) = asForm s := by
    funext x y z
    exact tighten_eval x y z s
  rw [← he]
  exact inside_sound_raw h

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem quarter_bounds :
    Bounds (coeff (asForm (quarter t333_0)) 6) 285124 285125 ∧
    Bounds (coeff (asForm (quarter t221_0)) 1) 60107 60108 := by
  constructor <;> apply inside_sound <;> decide +kernel

theorem sample_bounds :
    Bounds (coeff (asForm (sample 2)) 3) (-2543820) (-2543810) ∧
    Bounds (coeff (asForm (sample 1)) 3) 331800 331810 ∧
    Bounds (coeff (asForm (sample 0)) 3) 1373990 1374000 ∧
    Bounds (coeff (asForm (sample 2)) 2) 983040 983050 ∧
    Bounds (coeff (asForm (sample 1)) 2) 39240 39250 ∧
    Bounds (coeff (asForm (sample 0)) 2) (-1286120) (-1286110) := by
  refine ⟨inside_sound ?_,inside_sound ?_,inside_sound ?_,inside_sound ?_,inside_sound ?_,
    inside_sound ?_⟩ <;> decide +kernel

end
end Heptagon.ShortEdge.Sensitivity
