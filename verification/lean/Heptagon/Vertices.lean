module

public import Heptagon.Fans

@[expose] public section

/- The inequalities used by the packing theorem really describe the
   convex hull of seven equally spaced vertices on the unit circle. -/
namespace Heptagon
noncomputable section
open Real

def unit (a : ℝ) : ℂ := ⟨cos a,sin a⟩
def vertex (w : ℝ) (p : Pt) (j : ℤ) := p.asC + unit (w+t-j*(2*t))
def vertices (w : ℝ) (p : Pt) := vertex w p '' (idx : Set ℤ)

variable {w a b : ℝ} {p : Pt} {i j : ℤ} {z z' : ℂ}

theorem unit_norm (a : ℝ) : ‖unit a‖ = 1 := by
  have e : unit a = Complex.exp (a*Complex.I) := by
    apply Complex.ext <;> simp [unit]
  exact e ▸ Complex.norm_exp_ofReal_mul_I a

theorem vertex_mod (w : ℝ) (p : Pt) (j : ℤ) : vertex w p j = vertex w p (j%7) := by
  have rem : (((j%7:ℤ):ℝ)+7*((j/7:ℤ):ℝ)) = j := by
    exact_mod_cast Int.emod_add_mul_ediv j 7
  have eq : w+t-j*(2*t) = w+t-((j%7:ℤ):ℝ)*(2*t)+((-(j/7):ℤ):ℝ)*(2*π) := by
    rw [← t_seven,Int.cast_neg]
    linarith [congrArg (fun x : ℝ => x*t) rem]
  unfold vertex unit
  rw [eq,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem vertex_in (w : ℝ) (p : Pt) (j : ℤ) : vertex w p j ∈ vertices w p :=
  ⟨j%7,idx_mod j,(vertex_mod _ _ _).symm⟩

theorem axes_vertex (w : ℝ) (p : Pt) (i j : ℤ) :
    axes w p i (vertex w p j) = (cos (t+((i-j:ℤ):ℝ)*(2*t)),sin (t+((i-j:ℤ):ℝ)*(2*t))) := by
  have eq : t+((i-j:ℤ):ℝ)*(2*t) = (w+t-j*(2*t))+(-w+i*(2*t)) := by push_cast; ring
  rw [eq,Real.cos_add (w+t-j*(2*t)),Real.sin_add (w+t-j*(2*t))]
  simp only [axes,vertex,Pt.asC,unit,Complex.add_re,Complex.add_im,add_sub_cancel_left]
  apply Prod.ext <;> dsimp
  ring

theorem axes_affine (w : ℝ) (p : Pt) (i : ℤ) (h : a+b = 1) (z z' : ℂ) :
    axes w p i (a • z + b • z') = a • axes w p i z + b • axes w p i z' := by
  apply Prod.ext <;>
    simp only [axes,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    rw [show b = 1-a by linarith] <;> ring

theorem axes_inj (w : ℝ) (p : Pt) (i : ℤ) : Function.Injective (axes w p i) := by
  intro z z' e
  let a := -w+i*(2*t)
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  dsimp only [axes] at h1 h2
  have x := congrArg (fun r : ℝ => r*cos a) h1
  have y := congrArg (fun r : ℝ => r*sin a) h2
  have x' := congrArg (fun r : ℝ => r*sin a) h1
  have y' := congrArg (fun r : ℝ => r*cos a) h2
  have hx := congrArg (fun r : ℝ => r*(z.re-z'.re)) (Real.sin_sq_add_cos_sq a)
  have hy := congrArg (fun r : ℝ => r*(z.im-z'.im)) (Real.sin_sq_add_cos_sq a)
  unfold a at *
  exact Complex.ext (by linarith) (by linarith)

theorem vertices_subset (w : ℝ) (p : Pt) : vertices w p ⊆ closedCopy w p := by
  rintro _ ⟨j,_,rfl⟩ i
  rw [axes_vertex]
  exact cos_vertex _

theorem closedCopy_convex (w : ℝ) (p : Pt) : Convex ℝ (closedCopy w p) := by
  intro z hz z' hz' a b ha hb h i
  rw [axes_affine _ _ _ h]
  change a*(axes w p i z).1+b*(axes w p i z').1 ≤ u
  linarith [mul_le_mul_of_nonneg_left (hz i) ha,mul_le_mul_of_nonneg_left (hz' i) hb,
    congrArg (fun k : ℝ => k*u) h]

theorem openCopy_interior (w : ℝ) (p : Pt) : openCopy w p = interior (closedCopy w p) := by
  apply Set.Subset.antisymm (interior_maximal (copy_subset w p) (openCopy_isOpen w p))
  intro z hz
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  rw [openCopy_def]
  intro i
  let a := -w+i*(2*t)
  let z' := z + (ε/2) • unit (-a)
  have near : z' ∈ Metric.ball z ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    unfold z'
    rw [add_sub_cancel_left,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hs := ball near i
  have eq : (axes w p i z').1 = (axes w p i z).1+ε/2 := by
    simp only [axes,z',Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,unit,Real.cos_neg,Real.sin_neg,a]
    linarith [congrArg (fun r : ℝ => ε*r) (Real.sin_sq_add_cos_sq (-w+i*(2*t)))]
  linarith

end
end Heptagon
