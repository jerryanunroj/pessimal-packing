module

public import Example.Configuration

@[expose] public section

/- The horizontal slide of Figure 3. The numerical assertions are
   Pessimal.Seven.Slide.table. The geometric assertions below use the
   article's fixed heptagon H, without any density hypothesis. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Real Set Heptagon.ShortEdge

structure Result (s : ℝ) : Prop where
  packing : Pessimal.Family H (four s)
  base : H ∩ translate (V s) H = {1}
  upperLeft : SideContact (3*t) 0 (W s)
  upperRight : SideContact (5*t) (V s) (W s)
  lowerLeft : SideContact (-(3*t)) 0 (B s)
  lowerRight : SideContact (-(5*t)) (V s) (B s)
  gap : Disjoint (Pessimal.turn (W s) H) (Pessimal.turn (B s) H)
  chord : Seg H (V s) (left s)
  extremal : V s / 2 ∈ frontier (sym H)
  endpoints : p s + z s = P s ∧ q s + z s = Q s
  faces : Face (5*t) (p s) ∧ Face (3*t) (P s) ∧ Face (-(5*t)) (q s) ∧ Face (-(3*t)) (Q s)
  sections : ∀ r : ℝ, (p s + r • z s ∈ H ↔ r ∈ Icc (0:ℝ) 1) ∧
    (q s + r • z s ∈ H ↔ r ∈ Icc (0:ℝ) 1)
  unique : ∀ a b : ℂ, Seg H (z s) a → Seg H (z s) b →
    (Pessimal.det (z s) (a-b) = F H (z s) ↔ a = p s ∧ b = q s)
  parallelogram : inscribed s ⊆ H ∧ Pessimal.area (inscribed s) = F H (z s)
  upperArea : upper s = critical - C*s + sin (3*t)*s^2/2
  lowerArea : lower s = critical + C*s + sin (3*t)*s^2/2
  halfArea : F H (V s/2) = critical + sin (3*t)*s^2/2
  mean : upper s + C*s = F H (z s) ∧ lower s - C*s = F H (z s) ∧
    (upper s + lower s)/2 = F H (z s)
  minimum : critical ≤ F H (z s) ∧ (F H (z s) = critical ↔ s = 0)
  rawLoss : 0 < s → upper s < critical
  marked : Packed mark (centers s)
  transfer : flow mark origin (toPt (V s)) = C*s
  correctedAreas : corrected origin (toPt (V s)) (toPt (W s)) = F H (z s) ∧
    corrected (toPt (V s)) origin (toPt (B s)) = F H (z s)

theorem slide {s : ℝ} (hs : |s| ≤ 15/100) : Result s where
  packing := four_pack hs
  base := horizontal_contact (small hs)
  upperLeft := upper_left hs
  upperRight := upper_right hs
  lowerLeft := lower_left hs
  lowerRight := lower_right hs
  gap := vertical_disjoint s
  chord := full_width (small hs)
  extremal := direction (small hs)
  endpoints := ⟨p_end s,q_end s⟩
  faces := ⟨facep hs,faceP hs,faceq hs,faceQ hs⟩
  sections r := ⟨upper_section hs r,lower_section hs r⟩
  unique _ _ := F_iff hs
  parallelogram := ⟨inscribed_subset hs,inscribed_area hs⟩
  upperArea := upper_area hs
  lowerArea := lower_area hs
  halfArea := F_value hs
  mean := pair_mean hs
  minimum := F_min hs
  rawLoss := upper_lt hs
  marked := packed hs
  transfer := horizontal_flow (within_clip hs) mark_U (mark_V hs)
  correctedAreas := corrections hs

end
end Pessimal.Seven.Slide
