module

public import Near.Sample
public import Heptagon.Vertices

@[expose] public section

namespace Pessimal.Near
noncomputable section

def m (i : Fin 7) : ℂ := Heptagon.unit (2*(i.val:ℝ)*Heptagon.t)
def c : ℝ := 4*Heptagon.u^2-2
def a : ℝ := 3/4-c/2
def b : ℝ := c/4

end
end Pessimal.Near

