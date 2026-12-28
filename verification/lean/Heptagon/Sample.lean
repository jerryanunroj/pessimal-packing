module

public import Heptagon.Squares

@[expose] public section

/- Average the area in a moving square by slicing a single measurable
   subset of the product of two planes in either order. -/
namespace Heptagon
noncomputable section
open MeasureTheory

def sample (W B : Set ℂ) (L : ℝ) : Set (ℂ × ℂ) :=
  {a | a.1 ∈ W ∧ a.2 ∈ B ∧ a.2 ∈ square a.1 L}

variable {W B : Set ℂ} {L : ℝ} {k : ENNReal}

theorem sample_measurable (mw : MeasurableSet W) (mb : MeasurableSet B) (L : ℝ) :
    MeasurableSet (sample W B L) := by
  have mr := measurableSet_le (f:=fun a : ℂ × ℂ => |a.2.re-a.1.re|) (g:=fun _ => L)
    (by fun_prop) measurable_const
  have mi := measurableSet_le (f:=fun a : ℂ × ℂ => |a.2.im-a.1.im|) (g:=fun _ => L)
    (by fun_prop) measurable_const
  exact (mw.preimage measurable_fst).inter ((mb.preimage measurable_snd).inter (mr.inter mi))

theorem sample_swap (mw : MeasurableSet W) (mb : MeasurableSet B) (L : ℝ) :
    volume (sample W B L) = volume (sample B W L) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (sample_measurable mw mb L),
    Measure.prod_apply_symm (sample_measurable mb mw L)]
  apply lintegral_congr
  intro z
  apply congrArg volume
  ext y
  exact ⟨fun h => ⟨h.2.1,h.1,square_symm h.2.2⟩,fun h => ⟨h.2.1,h.1,square_symm h.2.2⟩⟩

theorem sample_integral (mw : MeasurableSet W) (mb : MeasurableSet B) (L : ℝ) :
    volume (sample W B L) =
      ∫⁻ z, W.indicator (fun x => volume (B ∩ square x L)) z := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (sample_measurable mw mb L)]
  apply lintegral_congr
  intro z
  by_cases h : z ∈ W
  · rw [Set.indicator_of_mem h]
    apply congrArg volume
    ext y
    exact ⟨fun f => f.2,fun f => ⟨h,f⟩⟩
  · rw [Set.indicator_of_notMem h]
    have e : Prod.mk z ⁻¹' sample W B L = ∅ := by
      ext y
      exact iff_of_false (fun f => h f.1) (Set.notMem_empty _)
    rw [e,measure_empty]

theorem sample_upper (mw : MeasurableSet W) (mb : MeasurableSet B)
    (up : ∀ z ∈ W, volume (B ∩ square z L) ≤ k) :
    volume (sample W B L) ≤ k * volume W := by
  rw [sample_integral mw mb,← lintegral_indicator_const mw k]
  apply lintegral_mono
  intro z
  by_cases h : z ∈ W
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact up z h
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem sample_lower (mw : MeasurableSet W) (mb : MeasurableSet B)
    (lo : ∀ z ∈ W, k ≤ volume (B ∩ square z L)) :
    k * volume W ≤ volume (sample W B L) := by
  rw [sample_integral mw mb,← lintegral_indicator_const mw k]
  apply lintegral_mono
  intro z
  by_cases h : z ∈ W
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact lo z h
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem sample_estimate (mw : MeasurableSet W) (mb : MeasurableSet B)
    {k' : ENNReal}
    (lo : ∀ z ∈ W, k ≤ volume (B ∩ square z L))
    (up : ∀ z ∈ B, volume (W ∩ square z L) ≤ k') :
    k * volume W ≤ k' * volume B :=
  (sample_lower mw mb lo).trans_eq (sample_swap mw mb L) |>.trans (sample_upper mb mw up)

end
end Heptagon
