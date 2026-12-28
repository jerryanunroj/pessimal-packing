module

public import Heptagon.Plane
public import KernelH.Pair

@[expose] public section

namespace Heptagon
noncomputable section
open Real

/-- The angle w of an outward side normal marks the copy centered at p. -/
def interiorAt (w : ℝ) (p X : Pt) : Prop := Inside (-w) (X.x-p.x) (X.y-p.y)

def Nonoverlap (ω : Pt → ℝ) (p q : Pt) : Prop :=
  ∀ X, interiorAt (ω p) p X → interiorAt (ω q) q X → False

def Packed (ω : Pt → ℝ) (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nonoverlap ω p q

def phaseA (ω : Pt → ℝ) (p q : Pt) := arg p q - ω p
def phaseB (ω : Pt → ℝ) (p q : Pt) := arg p q + π - ω q
def flow (ω : Pt → ℝ) (p q : Pt) :=
  ShortEdge.pair (len p q) (phaseA ω p q) (phaseB ω p q)

theorem flow_reverse {p q : Pt} (ω : Pt → ℝ) (h : p ≠ q) : flow ω q p = -flow ω p q := by
  have a : Same (phaseA ω q p) (phaseB ω p q) := (arg_reverse h).sub (Same.refl _)
  have b : Same (phaseB ω q p) (phaseA ω p q) := by
    apply (((arg_reverse h).add (Same.refl π)).sub (Same.refl (ω p))).trans
    exact ⟨7,by push_cast; unfold phaseA; linarith [t_seven]⟩
  rw [flow,flow,len_symm q p]
  exact ShortEdge.pair_rev _ a b

theorem interior_disk {w : ℝ} {p X : Pt} (h : interiorAt w p X) : d2 p X < 1 := by
  by_contra! h1
  have hp : 1 ≤ len p X :=
    (sq_le_sq₀ (by norm_num) (len_nonneg p X)).mp (by linarith [len_sq p X])
  have hn : p ≠ X := by rintro rfl; norm_num at h1
  obtain ⟨hx,hy⟩ := arg_eq hn
  obtain ⟨n,he⟩ := reduce_angle (arg p X-w) t_pos
  have z := h n
  rw [hx,hy] at z
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [t_seven,t_pos]) he
  rw [Real.cos_abs,show arg p X-w+n*(2*t) = arg p X+(-w+n*(2*t)) by ring,
    Real.cos_add] at hc
  have ht := mul_le_mul hp hc u_pos.le (len_nonneg p X)
  change 1*u ≤ _ at ht
  unfold u at z ht
  linarith

theorem distant (ω : Pt → ℝ) {p q : Pt} (h : 4 ≤ d2 p q) : Nonoverlap ω p q := by
  intro X h1 h2
  linarith [interior_disk h1,interior_disk h2,d2_triangle p q X]

theorem Nonoverlap.symm {ω : Pt → ℝ} {p q : Pt} (h : Nonoverlap ω p q) :
    Nonoverlap ω q p := fun X hq hp => h X hp hq

theorem Nonoverlap.along {ω : Pt → ℝ} {p q : Pt} (h : Nonoverlap ω p q) (hne : p ≠ q) :
    Apart (len p q) (phaseA ω p q) (phaseB ω p q) := by
  refine ⟨len_nonneg _ _,?_⟩
  intro x y h1 h2
  let z := arg p q
  let X : Pt := ⟨p.x + x*cos z - y*sin z, p.y + x*sin z + y*cos z⟩
  have hx : (X.x-p.x)*cos z + (X.y-p.y)*sin z = x := by
    dsimp only [X]
    linarith [congrArg (fun k : ℝ => x*k) (Real.sin_sq_add_cos_sq z)]
  have hy : -(X.x-p.x)*sin z + (X.y-p.y)*cos z = y := by
    dsimp only [X]
    linarith [congrArg (fun k : ℝ => y*k) (Real.sin_sq_add_cos_sq z)]
  have e₀ : (q.x-p.x)*cos z+(q.y-p.y)*sin z=len p q := by
    rw [(arg_eq hne).1,(arg_eq hne).2]
    unfold z
    linarith [congrArg (fun k : ℝ => len p q*k) (Real.sin_sq_add_cos_sq (arg p q))]
  have e₁ : (q.x-p.x)*sin z-(q.y-p.y)*cos z=0 := by
    rw [(arg_eq hne).1,(arg_eq hne).2]
    unfold z
    ring
  apply h X
  · unfold interiorAt
    rw [Inside.in_frame (-z), Real.cos_neg,Real.sin_neg,
      show -ω p- -z=phaseA ω p q by unfold phaseA z; ring,
      show (X.x-p.x)*cos z-(X.y-p.y)* -sin z=x by linarith,
      show (X.x-p.x)* -sin z+(X.y-p.y)*cos z=y by linarith]
    exact h1
  · unfold interiorAt
    rw [Inside.in_frame (-(z+π)),Real.cos_neg,Real.sin_neg,Real.cos_add_pi,Real.sin_add_pi,
      neg_neg,show -ω q- -(z+π)=phaseB ω p q by unfold phaseB z; ring,
      show (X.x-q.x)* -cos z-(X.y-q.y)*sin z=len p q-x by linarith,
      show (X.x-q.x)*sin z+(X.y-q.y)* -cos z= -y by linarith]
    exact h2

theorem Packed.spacing {ω : Pt → ℝ} {S : Finset Pt} (h : Packed ω S)
    {p q : Pt} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) : μ ≤ d2 p q := by
  have hl := ((h p hp q hq ne).along ne).incirc
  rw [← len_sq]
  exact m_sq.trans (pow_le_pow_left₀ (by linarith [m_lo]) hl 2)

theorem Packed.spacing2 {ω : Pt → ℝ} {S : Finset Pt} (h : Packed ω S)
    {p q : Pt} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) : 2 < d2 p q :=
  lt_of_lt_of_le (by norm_num [μ]) (h.spacing hp hq ne)

end
end Heptagon
