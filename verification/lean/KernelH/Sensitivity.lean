module

public import KernelH.Sensitivity.Edge
public import KernelH.Sensitivity.Simplex
public import KernelH.Sensitivity.Slope

@[expose] public section

/- The two parameter restrictions at the end of the coefficient
calculation. They are necessary for this coefficient test. They do
not assert that these parameters are necessary for the geometry. -/
namespace Heptagon.ShortEdge.Sensitivity
noncomputable section
open Table

def phases (t : Tile) (p : Bary) := (t.a.z p,t.b.z p,t.c.z p)
def weights (t : Tile) (p : Bary) := (w (t.a.z p),w (t.b.z p),w (t.c.z p))

theorem transfer_coordinates {p : Bary} (h : p.ok) :
    phases t333_0 p = (-(1-p.a),-(1-p.b),-(1-p.c)) ∧
    phases t221_0 p = (1-p.a,1-p.b,1-p.c) ∧
    weights t333_0 p = (p.a,p.b,p.c) ∧ weights t221_0 p = (p.a,p.b,p.c) := by
  have hw (r : Row) (hr : r.ready = true) : w (r.z p) = r.wt p := (Row.wt_eq hr h).symm
  unfold weights
  rw [hw t333_0.a (by decide),hw t333_0.b (by decide),hw t333_0.c (by decide),
    hw t221_0.a (by decide),hw t221_0.b (by decide),hw t221_0.c (by decide)]
  norm_num [phases,t333_0,t221_0,Row.wt,Row.z,Node.wt,Bary.lin]
  exact ⟨⟨by linarith only [h.2.2.2],by linarith only [h.2.2.2],by linarith only [h.2.2.2]⟩,
    by linarith only [h.2.2.2],by linarith only [h.2.2.2],by linarith only [h.2.2.2]⟩

theorem star_angles {p : Bary} (h : p.ok) (μ : ℝ) :
    ((starA.fit p).p.x,(middle p μ).p.x,(starC.fit p).p.x) = (2+p.c,2,3-p.c) := by
  norm_num [middle,starA,starB,starC,t223_0,Line.fit,Row.fit,Row.pose,Row.q,Bary.lin]
  linarith only [h.2.2.2]

theorem transfer_edges (r : ℝ) :
    Edge (transfer t333_0 r) (coeff (transfer t333_0 r)) ∧
    Edge (transfer t221_0 r) (coeff (transfer t221_0 r)) :=
  ⟨(Homogeneous.expansion ⟨_,expansion_333 r⟩).edge,
    (Homogeneous.expansion ⟨_,expansion_221 r⟩).edge⟩

theorem star_edge (μ : ℝ) : Edge (starPoly μ) (fun i => P i μ) :=
  (Homogeneous.expansion ⟨_,star_expansion μ⟩).edge

/-- The 333 and 221 tests already exclude r ≤ 0.18 and r ≥ 0.265.
The monomials used are a⁶c and ac⁶, respectively. -/
theorem why_quarter {r : ℝ} (h₃ : EdgeTest (transfer t333_0 r))
    (h₂ : EdgeTest (transfer t221_0 r)) : 18/100 < r ∧ r < 265/1000 :=
  transfer_necessary (h₃.coeff_nonneg ⟨_,expansion_333 r⟩ (by decide))
    (h₂.coeff_nonneg ⟨_,expansion_221 r⟩ (by decide))

/-- The edge b = 0 on the starred 223 triangle with bits (1,1,0)
already excludes μ ≤ 0.42 and μ ≥ 0.52, by a³c⁴ and a²c⁵. -/
theorem why_half {μ : ℝ} (h : EdgeTest (starPoly μ)) : 42/100 < μ ∧ μ < 52/100 :=
  slope_necessary (h.coeff_nonneg ⟨_,star_expansion μ⟩ (by decide))
    (h.coeff_nonneg ⟨_,star_expansion μ⟩ (by decide))

end
end Heptagon.ShortEdge.Sensitivity
