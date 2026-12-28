module

public import Universal.Frame

@[expose] public section

/- Translations preserve the hypotheses used in the section arguments. -/
namespace Pessimal
noncomputable section
open Set MeasureTheory

variable {z w : ℂ} {K : Set ℂ} {d : ℝ}

theorem Body.shift_image (hK : Body K) (t : ℂ) : Body ((fun p => t+p) '' K) where
  compact := hK.compact.image (continuous_const.add continuous_id)
  convex := hK.convex.vadd t
  interior_nonempty := by
    have he : (fun p => t+p) '' interior K = interior ((fun p => t+p) '' K) :=
      (Homeomorph.addLeft t).image_interior K
    rw [← he]
    exact hK.interior_nonempty.image _

theorem strictConvex_translate (hK : StrictConvex ℝ K) (t : ℂ) :
    StrictConvex ℝ ((fun p => t+p) '' K) :=
  hK.vadd t

theorem frontier_translate (t : ℂ) (K : Set ℂ) :
    frontier ((fun p => t+p) '' K) = (fun p => t+p) '' frontier K :=
  ((Homeomorph.addLeft t).image_frontier K).symm

theorem sym_translate (t : ℂ) (K : Set ℂ) : sym ((fun p => t+p) '' K) = sym K := by
  ext u
  constructor
  · rintro ⟨_, ⟨p,hp,rfl⟩, _, ⟨q,hq,rfl⟩, h⟩
    refine ⟨p,hp,q,hq,?_⟩
    simpa only [add_sub_add_left_eq_sub] using h
  · rintro ⟨p,hp,q,hq,h⟩
    refine ⟨t+p, mem_image_of_mem _ hp, t+q, mem_image_of_mem _ hq, ?_⟩
    rw [add_sub_add_left_eq_sub, h]

theorem area_shift_image (t : ℂ) (K : Set ℂ) : area ((fun p => t+p) '' K) = area K := by
  unfold area Measure.real
  rw [image_add_left, measure_preimage_add]

theorem Seg.translate {x p : ℂ} (hp : Seg K x p) (t : ℂ) :
    Seg ((fun v => t+v) '' K) x (t+p) :=
  ⟨mem_image_of_mem _ hp.1, by rw [add_assoc]; exact mem_image_of_mem _ hp.2⟩

theorem Seg.translate_frontier {x p : ℂ} (hp : Seg (frontier K) x p) (t : ℂ) :
    Seg (frontier ((fun v => t+v) '' K)) x (t+p) := by
  rw [frontier_translate]
  exact hp.translate t

theorem ChordBound.translate (hb : ChordBound K d) (t : ℂ) :
    ChordBound ((fun p => t+p) '' K) d := by
  intro x hx
  rw [sym_translate] at hx
  obtain ⟨p,q,hp,hq,hd⟩ := hb x hx
  refine ⟨t+p, t+q, hp.translate t, hq.translate t, ?_⟩
  rw [add_sub_add_left_eq_sub]
  exact hd

end
end Pessimal
