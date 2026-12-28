module

public import Packing.OrbitModel
public import Packing.AllStars

@[expose] public section

/- Equality in a doubly periodic packing forces congruence of the
entire family of copies. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Set Metric

variable {A : PlanePacking} {x τ : ℂ} {S : Set (Set ℂ)}

theorem rotate_copy {θ : ℝ} {e : ℂ ≃ᵢ ℂ} (he : ∀ z, e z = x + unit θ * z)
    (p : Pt) (w : ℝ) :
    e '' closedCopy w p = closedCopy (θ+w) (toPt (x + unit θ * p.asC)) := by
  let a := Circle.exp w
  let f := (rotation a).toIsometryEquiv.trans (IsometryEquiv.addLeft p.asC)
  have ha : (a:ℂ) = unit w := by
    apply Complex.ext <;> simp [a,unit,Circle.coe_exp]
  have hf (z : ℂ) : f z = p.asC + unit w * z := by rw [← ha]; rfl
  rw [← regular_image f p w hf,image_image]
  apply regular_image (f.trans e)
  intro z
  rw [IsometryEquiv.trans_apply,he,hf,asC_toPt,← unit_mul]
  ring

theorem Base.congruent (h : Base A x τ) (hs : AllStars A) (hl : LocalRigid) :
    ∃ e : ℂ ≃ᵢ ℂ, (fun H => e '' H) '' model = copies A := by
  let t₀ : Circle := ⟨τ,by change τ ∈ sphere (0:ℂ) 1; rw [mem_sphere,dist_zero_right,h.norm]⟩
  obtain ⟨θ,hθ⟩ := unit_circle t₀
  change τ = unit θ at hθ
  let f := (rotation t₀).toIsometryEquiv.trans (IsometryEquiv.addLeft x)
  let e := (IsometryEquiv.addLeft offset).trans f
  have hf (z : ℂ) : f z = x + unit θ * z := by rw [← hθ]; rfl
  let P := fun i => toPt (x + τ * (center i).asC)
  have he (i : Bool × ℤ × ℤ) :
      e '' doubleCopy regular horizontal vertical (-offset) i =
        closedCopy (A.mark (P i)) (P i) := by
    have hie (T : Set ℂ) : e '' T = f '' translate offset T := by
      rw [translate,image_image]; rfl
    rw [hie]
    rw [identify,rotate_copy hf,← hθ]
    apply same_copy
    apply spin_iff.mp
    have hg := (h.model_sites hs hl i).phase
    rw [center_mark]
    change spin _ = spin (A.mark (P i))
    rw [show spin (A.mark (P i)) = _ from hg,hθ]
    split
    · rw [spin_add_t]; rfl
    · rw [add_zero]; rfl
  refine ⟨e,?_⟩
  ext H
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,(h.model_sites hs hl i).mem,he i⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,rfl⟩ := h.exhaustive hs hl p hp
    exact ⟨_,⟨i,rfl⟩,he i⟩

theorem unique_of_local (budget : LocalBudget) (hl : LocalRigid)
    (hs : Pessimal.Family regular S) (hp : DoublyPeriodic S) {c : ℝ → ℂ}
    (hd : Pessimal.densityOf S c = density) :
    ∃ e : ℂ ≃ᵢ ℂ, (fun H => e '' H) '' model = S := by
  obtain ⟨A,a,b,hA,rfl⟩ := represent hs hp
  have hall : AllStars A := hA.all_stars budget hd
  obtain ⟨x,y,z,τ,up,hτ,hx,hy,hz,ey,ez⟩ := hall.initial hl (hA.nonempty hd)
  have hbase : Base A x τ := ⟨hτ,hx,ey ▸ hy⟩
  exact hbase.congruent hall hl

end
end Pessimal.Seven

