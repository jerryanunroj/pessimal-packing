module

public import Near.Nominal

@[expose] public section

/- A polynomial choice of direction. Its first variation is that of
the altitude, with the squared length in the denominator frozen at
the regular heptagon. -/
namespace Pessimal.Near
noncomputable section
open Heptagon

def scalar (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

def tilt (M : Shape) (i : Fin 7) : ℝ :=
  1/2 + (c^2+3*c+4)/7 *
    scalar (M i - ray M (i+3) (1/2)) (side M (i+3))

def w (M : Shape) (i : Fin 7) : ℂ := trial M i (tilt M i)

def denT (M : Shape) (i : Fin 7) : ℝ := det (side M (i+1)) (side M (i+2))
def denB (M : Shape) (i : Fin 7) : ℝ := det (side M (i+4)) (side M (i+5))

def topA (M : Shape) (i : Fin 7) : ℝ := -det (w M i) (side M (i+2)) / denT M i
def topB (M : Shape) (i : Fin 7) : ℝ := det (w M i) (side M (i+1)) / denT M i
def lowA (M : Shape) (i : Fin 7) : ℝ := -det (w M i) (side M (i+4)) / denB M i
def lowB (M : Shape) (i : Fin 7) : ℝ := det (w M i) (side M (i+5)) / denB M i

def linear (M : Shape) (i : Fin 7) : ℝ :=
  topA M i * base M (i+1) + topB M i * base M (i+2) +
  lowA M i * base M (i+5) + lowB M i * base M (i+4)

def quad (M : Shape) (i : Fin 7) : ℝ :=
  topA M i * det (w M i) (side M (i+1)) + lowA M i * det (w M i) (side M (i+5))

def score (M : Shape) (i : Fin 7) : ℝ := linear M i - quad M i

def width (M : Shape) (i : Fin 7) : ℝ := -2 * det (w M i) (side M (i+3))

def middle (M : Shape) (i : Fin 7) : ℝ := (linear M i - 2*quad M i) / width M i

def loss (M : Shape) (i : Fin 7) : ℝ := twice M - 4*density * score M i

/-- Prices of the five heights in one direction, rounded upwards
with slack to hold on a neighborhood. -/
def cost (M : Shape) (g : Heights) (i : Fin 7) : ℝ :=
  (314/100) * (high M g (i+1) 0 + high M g (i+5) 4) +
  (113/100) * (high M g (i+2) 1 + high M g (i+4) 3) +
  (2626/1000) * high M g (i+3) 2

structure Conditions (M : Shape) (i : Fin 7) : Prop where
  denT_pos : 0 < denT M i
  denB_pos : 0 < denB M i
  width_pos : 0 < width M i
  quad_pos : 0 < quad M i
  topA_pos : 0 < topA M i
  topB_pos : 0 < topB M i
  lowA_pos : 0 < lowA M i
  lowB_pos : 0 < lowB M i
  middle_pos : 0 < middle M i
  topA_lt : 4*density*topA M i < 314/100
  topB_lt : 4*density*topB M i < 113/100
  lowA_lt : 4*density*lowA M i < 314/100
  lowB_lt : 4*density*lowB M i < 113/100
  middle_lt : 4*density*middle M i < 2626/1000

end
end Pessimal.Near
