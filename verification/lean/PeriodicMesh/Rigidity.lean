module

public import PeriodicMesh.Transfer
public import Packing.ShortPair

@[expose] public section

namespace Pessimal.Averaging.H7
noncomputable section
open Set
open Heptagon hiding Family densityOf turn det
open Seven (H copies offset)
open scoped Classical
variable {A : PlanePacking} {a b : ℂ} {p q r s : Pt} {n : ℕ}

variable {c : ℝ → ℂ} {S : Set (Set ℂ)}

/-- Any two centers closer than two determine one directed edge of
the chosen periodic triangulation. -/
theorem Triangulation.short_edge (T : Triangulation A a b) (hs : Saturated H (copies A))
    (hp : p ∈ A.centers) (hq : q ∈ A.centers) (h : p ≠ q) (hd : len p q < 2) :
    ∃ r, T.Selected p q r := by
  have hpack : Packed A.mark (near A p) :=
    fun x hx y hy => A.clear x (mem_near.mp hx).1 y (mem_near.mp hy).1
  have hm : p ∈ near A p := mem_near.mpr ⟨hp,by norm_num⟩
  have hn : q ∈ near A p := by
    have hq' := pow_le_pow_left₀ (len_nonneg p q) hd.le 2
    rw [len_sq] at hq'
    exact mem_near.mpr ⟨hq,by linarith only [hq']⟩
  obtain ⟨x,y,L,he⟩ := Seven.short_support hpack (T.local_gener p hp) hm hn h hd
  obtain ⟨r,hr⟩ := L.face hm hn he (T.inside hs hp h)
  exact ⟨r,T.selected_of_dart hs hr⟩

theorem Face.tight (h : Face A p q r) (hs : Saturated H (copies A))
    (he : score A p q r = critical) : Seven.Tight A p q r := by
  obtain ⟨C,hq,hr,hm⟩ := h.circle
  obtain ⟨z,hz,hz'⟩ := covering hs C
  have hp' := (hm z hz).trans hz'.le
  have hq' := hq.symm.trans_le hp'
  have hr' := hr.symm.trans_le hp'
  exact ⟨h.first,h.second,h.third,h.direct,disk_diameter hp' hq',disk_diameter hq' hr',
    disk_diameter hr' hp',h.radius hs,sub_eq_zero.mpr he⟩

/-- Supply the star hypotheses of the geometric continuation proof
directly from equality in the paired-transfer calculation. -/
theorem paired_stars (hp : Seven.Periods A a b) (hd : densityOf (copies A) c = density) :
    Seven.AllStars A := by
  obtain ⟨x,y,hxy,hw⟩ := sparse hp 10
  have hs := paired_saturated (family A) (periods hp).periodic hd
  obtain ⟨T,_,_,h,_⟩ := triangulate hxy hw hs
  have ht {p q r} (hf : T.Selected p q r) := hf.1.tight hs (h.score_eq hxy hs hd hf)
  intro p h₁
  constructor
  · obtain ⟨q,r,hr⟩ := T.first_dart hs h₁
    exact ⟨q,r,ht (T.selected_of_dart hs hr)⟩
  · intro q h₂ hn hq
    obtain ⟨r,hr⟩ := T.short_edge hs h₁ h₂ hn hq
    exact ⟨r,ht hr⟩

/-- Equality of the entire packing up to a single plane isometry. -/
theorem paired_unique (hf : Family H S) (hp : DoublyPeriodic S)
    (hd : densityOf S c = density) :
    ∃ e : ℂ ≃ᵢ ℂ, (fun K => e '' K) '' Seven.articlePacking = S := by
  obtain ⟨A,a,b,hA,rfl⟩ := Seven.represent (Seven.family_H hf) hp
  have hall := paired_stars hA hd
  have hl : Seven.LocalRigid := @Heptagon.local_marked
  obtain ⟨x,y,z,τ,up,hτ,hx,hy,hz,ey,ez⟩ := hall.initial hl (hA.nonempty hd)
  have hbase : Seven.Base A x τ := ⟨hτ,hx,ey ▸ hy⟩
  obtain ⟨e,he⟩ := hbase.congruent hall hl
  let f := (IsometryEquiv.addLeft offset).symm.trans e
  have eq (K : Set ℂ) : f '' translate offset K = e '' K := by
    rw [translate,image_image]
    congr 1
    funext z
    exact congrArg e ((IsometryEquiv.addLeft offset).symm_apply_apply z)
  refine ⟨f,?_⟩
  rw [← Seven.translated_model,image_image]
  simpa only [eq] using he

end
end Pessimal.Averaging.H7
