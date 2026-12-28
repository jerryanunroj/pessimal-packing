module

public import Heptagon.Reference

@[expose] public section

namespace Heptagon
noncomputable section
open Real

def m := 2*u
def cap (l : ℝ) := min (17/250) (33/200*(l^2-m^2))

end
end Heptagon
