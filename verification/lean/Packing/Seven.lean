module

public import Packing.Construction
public import Heptagon.Congruence

@[expose] public section

/- The heptagon construction in the same definitions used for arbitrary bodies. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set MeasureTheory Filter Topology
open scoped Real

theorem body_closedCopy (w : ℝ) (p : Pt) : Body (closedCopy w p) :=
  ⟨by
    rw [closedCopy_hull]
    exact (idx.finite_toSet.image (vertex w p)).isCompact_convexHull ℝ,
    closedCopy_convex w p,⟨p.asC,open_at_center w p⟩⟩

theorem regular_copy : regular = closedCopy 0 origin := (closedCopy_hull _ _).symm

theorem body : Body regular := by rw [regular_copy]; exact body_closedCopy _ _

theorem area : Pessimal.area regular = 7*u*v := by
  rw [regular_copy, Pessimal.area,Measure.real,(copy_volumes _ _).2,
    ENNReal.toReal_ofReal (mul_pos (mul_pos (by norm_num) u_pos) v_pos).le]

theorem positive_copy (p : Pt) : translate p.asC regular = closedCopy 0 p := by
  apply regular_image (IsometryEquiv.addLeft p.asC)
  intro z
  change p.asC + z = _
  rw [show unit 0 = 1 by apply Complex.ext <;> simp [unit],one_mul]

theorem orientation_turn (p : Pt) : closedCopy π p = closedCopy t p := by
  have eq (j : ℤ) (z : ℂ) : axes π p j z = axes t p (j-3) z := by
    dsimp only [axes]
    rw [show -π+j*(2*t) = -t+((j-3:ℤ):ℝ)*(2*t) by push_cast; linarith [t_seven]]
  ext z
  constructor
  · intro h j
    have h' := h (j+3)
    rwa [eq,add_sub_cancel_right] at h'
  · intro h j
    rw [eq]
    exact h _

theorem negative_copy (p : Pt) : turn p.asC regular = closedCopy t p := by
  rw [← orientation_turn]
  have he := regular_image ((IsometryEquiv.neg ℂ).trans (IsometryEquiv.addLeft p.asC)) p π
    (fun z => by
      change p.asC + -z = _
      rw [show unit π = -1 by apply Complex.ext <;> simp [unit], neg_one_mul])
  rw [← he]
  simp only [turn,sub_eq_add_neg]
  rfl

def horizontal : ℂ := ⟨d,0⟩
def vertical : ℂ := ⟨0,2*Y⟩
def offset : ℂ := ⟨X,Y⟩
def center (i : Bool × ℤ × ℤ) : Pt :=
  toPt (periodVec horizontal vertical i.2 + if i.1 then 0 else offset)

theorem covolume : det horizontal vertical = 4 * critical := by
  simp [det,horizontal,vertical,critical]
  ring

theorem covolume_pos : 0 < det horizontal vertical := by
  simp only [det,horizontal,vertical,mul_zero,sub_zero]
  exact mul_pos d_pos (mul_pos (by norm_num) Y_pos)

theorem center_even (n : ℤ × ℤ) : center (true,n) ∈ coset 0 0 := by
  refine ⟨⟨n.1,?_⟩,⟨n.2,?_⟩⟩ <;> simp [center,toPt,periodVec,horizontal,vertical]

theorem center_odd (n : ℤ × ℤ) : center (false,n) ∈ coset X Y := by
  refine ⟨⟨n.1,?_⟩,⟨n.2,?_⟩⟩ <;> simp [center,toPt,periodVec,horizontal,vertical,offset]

theorem center_mem (i : Bool × ℤ × ℤ) : center i ∈ doubleLattice := by
  rcases i with ⟨r,n⟩
  cases r
  · exact Or.inr (center_odd n)
  · exact Or.inl (center_even n)

theorem center_injective : Function.Injective center := by
  rintro ⟨r,n⟩ ⟨s,m⟩ h
  have eq : r = s := by
    cases r <;> cases s
    · rfl
    · exact (cosets_disjoint (center_even m) (h ▸ center_odd n)).elim
    · exact (cosets_disjoint (center_even n) (h.symm ▸ center_odd m)).elim
    · rfl
  subst s
  have he := congrArg Pt.asC h
  simp only [center,asC_toPt,add_left_inj] at he
  have h1 := congrArg (coords covolume_pos.ne') he
  rw [coords_periodVec,coords_periodVec] at h1
  have h2 : n = m := by
    apply Prod.ext
    · exact_mod_cast (show (n.1:ℝ) = m.1 from congrArg Complex.re h1)
    · exact_mod_cast (show (n.2:ℝ) = m.2 from congrArg Complex.im h1)
  rw [h2]

theorem identify (i : Bool × ℤ × ℤ) :
    translate offset (doubleCopy regular horizontal vertical (-offset) i) =
      closedCopy (latticeMark (center i)) (center i) := by
  rcases i with ⟨r,n⟩
  cases r
  · rw [mark1 (center_odd _),← positive_copy]
    simp only [doubleCopy,center,asC_toPt,Bool.false_eq_true,ite_false,translate_comp]
    rw [add_comm offset]
  · rw [mark0 (center_even _),← negative_copy]
    simp only [doubleCopy,center,asC_toPt,ite_true,add_zero,
      turn,translate,image_image]
    congr 1
    funext x
    abel


theorem clear : DoubleClear regular horizontal vertical (-offset) := by
  intro i j hne
  apply disjoint_left.mpr
  intro z hz hz'
  have openAt {k : Bool × ℤ × ℤ} (hk : z ∈ interior (doubleCopy regular horizontal vertical (-offset) k)) :
      offset + z ∈ openCopy (latticeMark (center k)) (center k) := by
    rw [openCopy_interior,← identify,interior_translate]
    exact ⟨z,hk,rfl⟩
  exact lattice_clear (center_mem i) (center_mem j) (center_injective.ne hne)
    (toPt (offset+z)) (openAt hz) (openAt hz')

def model : Set (Set ℂ) := range (doubleCopy regular horizontal vertical (-offset))

theorem model_double : DoubleLattice regular model :=
  ⟨_,_,_,covolume_pos.ne',clear,rfl⟩

theorem model_limit (c : ℝ → ℂ) :
    Tendsto (fun R => fraction (⋃₀ model) (c R) R) atTop (𝓝 density) := by
  have ht := clear.density_limit body covolume_pos.ne' c
  rw [abs_of_pos covolume_pos,covolume,area] at ht
  have he : 2 * (7*u*v) / (4 * critical) = density := by
    rw [← density_eq]
    ring
  rwa [he] at ht

theorem model_density (c : ℝ → ℂ) : Pessimal.densityOf model c = density :=
  (model_limit c).limsup_eq

theorem lower_bound : density ≤ dlDensity regular :=
  (model_density _).symm.trans_le model_double.le_density

/-- This isolates the sole upper-bound input from the heptagon certificate.
The construction above proves double-lattice attainment independently. -/
theorem densities_of_upper
    (hu : ∀ S, Heptagon.Family S → Heptagon.densityOf S (fun _ => 0) ≤ density) :
    packingDensity regular = density ∧ dlDensity regular = density := by
  have hub : packingDensity regular ≤ density := by
    apply csSup_le
    · exact ⟨_,model,model_double.family,rfl⟩
    · rintro _ ⟨S,hs,rfl⟩
      exact hu S hs
  have hc := body.dlDensity_le
  exact ⟨le_antisymm hub (lower_bound.trans hc),le_antisymm (hc.trans hub) lower_bound⟩

end
end Pessimal.Seven

