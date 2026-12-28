module

public import Heptagon.Packing

@[expose] public section

namespace Heptagon.ShortEdge
noncomputable section
open Real

/-- The equal-phase pair is marked in the order in which its direction
    is a normal of the negative copy. The apex can lie on either side. -/
def Marked (ω : Pt → ℝ) (p q r : Pt) : Prop :=
  ∃ θ : ℝ, Same (ω p) (θ+t) ∧ Same (ω q) (θ+t) ∧ Same (ω r) θ ∧
    q.x-p.x = d*cos θ ∧ q.y-p.y = d*sin θ ∧
    ((r.x-p.x = X*cos θ-Y*sin θ ∧ r.y-p.y = X*sin θ+Y*cos θ) ∨
     (r.x-p.x = X*cos θ+Y*sin θ ∧ r.y-p.y = X*sin θ-Y*cos θ))

end
end Heptagon.ShortEdge
