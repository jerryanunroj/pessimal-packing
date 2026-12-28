module

public import Example.Flow

@[expose] public section

/- One assignment of marks describes all four copies and both faces.
   The ambient function only matters at the four specified centers. -/
namespace Pessimal.Seven.Slide
noncomputable section
open Heptagon Real Heptagon.ShortEdge Set

def mark (a : Pt) : ℝ := if |a.y| ≤ 15/100 then t else 0

def centers (s : ℝ) : Finset Pt := {origin,toPt (V s),toPt (W s),toPt (B s)}

variable {s : ℝ}

theorem mark_U : mark origin = t := by norm_num [mark,origin]
theorem mark_V (hs : |s| ≤ 15/100) : mark (toPt (V s)) = t := by
  simp [mark,toPt,V,hs]

theorem mark_W (hs : |s| ≤ 15/100) : mark (toPt (W s)) = 0 := by
  have h := mul_le_mul hs (abs_cos_le_one (3*t)) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h
  have he : 15/100 < (W s).im := by
    change 15/100 < Y+s*cos (3*t)
    linarith [Y_range.1]
  exact ite_eq_right (not_le.mpr (he.trans_le (le_abs_self _)))

theorem mark_B (hs : |s| ≤ 15/100) : mark (toPt (B s)) = 0 := by
  have h := mark_W (s := -s) (by rwa [abs_neg])
  rw [mark]
  apply ite_eq_right
  simp only [B,toPt,Complex.conj_im,abs_neg]
  intro he
  change |(toPt (W (-s))).y| ≤ 15/100 at he
  rw [mark,ite_eq_left he] at h
  exact t_pos.ne' h

private theorem copy_zero (x : ℂ) :
    Pessimal.turn x H = closedCopy 0 (toPt x) := by
  rw [← positive_copy,asC_toPt,H_eq,Pessimal.turn,Pessimal.turn,translate,image_image]
  simp

private theorem copy_t (x : ℂ) : translate x H = closedCopy t (toPt x) := by
  rw [H,translate_closedCopy,show origin.asC = 0 from rfl,add_zero]

theorem placements (hs : |s| ≤ 15/100) :
    closedCopy (mark origin) origin = H ∧
    closedCopy (mark (toPt (V s))) (toPt (V s)) = translate (V s) H ∧
    closedCopy (mark (toPt (W s))) (toPt (W s)) = Pessimal.turn (W s) H ∧
    closedCopy (mark (toPt (B s))) (toPt (B s)) = Pessimal.turn (B s) H := by
  rw [mark_U,mark_V hs,mark_W hs,mark_B hs]
  exact ⟨rfl,(copy_t _).symm,(copy_zero _).symm,(copy_zero _).symm⟩

theorem packed (hs : |s| ≤ 15/100) : Packed mark (centers s) := by
  have mem (a : Pt) (ha : a ∈ centers s) : closedCopy (mark a) a ∈ four s := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := placements hs
    simp only [centers,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [four,h₁,h₂,h₃,h₄]
  intro a ha b hb hne x hx hy
  have hd : Disjoint (interior (closedCopy (mark a) a)) (interior (closedCopy (mark b) b)) :=
    (four_pack hs).2 (mem a ha) (mem b hb) (fun e => hne (closedCopy_center e))
  rw [← openCopy_interior,← openCopy_interior,disjoint_left] at hd
  exact hd (a := x.asC) hx hy

theorem sloping_credits (hs : |s| ≤ 15/100) :
    credit mark (toPt (V s)) (toPt (W s)) origin = 0 ∧
    credit mark (toPt (W s)) origin (toPt (V s)) = 0 ∧
    credit mark origin (toPt (B s)) (toPt (V s)) = 0 ∧
    credit mark (toPt (B s)) (toPt (V s)) origin = 0 := by
  have h : Face (3*t) ((W s-0)/2) := by rw [sub_zero]; exact faceP hs
  have k : Face (-(3*t)) ((B s-0)/2) := by rw [sub_zero]; exact faceQ hs
  exact ⟨(slope_credit (facep hs) (mark_V hs) (mark_W hs) _).1,
    (slope_credit h mark_U (mark_W hs) _).2,
    (slope_credit k mark_U (mark_B hs) _).1,
    (slope_credit (faceq hs) (mark_V hs) (mark_B hs) _).2⟩

theorem turn_origin (x y : ℂ) : Heptagon.turn origin (toPt x) (toPt y) = Pessimal.det x y := by
  simp [Heptagon.turn,origin,toPt,Pessimal.det]

/-- Exactly the adjusted area from Heptagon.local_area_bound. -/
def corrected (a b c : Pt) : ℝ :=
  Heptagon.turn a b c/2 + credit mark a b c + credit mark b c a + credit mark c a b

theorem corrections (hs : |s| ≤ 15/100) :
    corrected origin (toPt (V s)) (toPt (W s)) = F H (z s) ∧
    corrected (toPt (V s)) origin (toPt (B s)) = F H (z s) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sloping_credits hs
  rw [corrected,corrected,h₁,h₂,h₃,h₄,horizontal_credit hs mark_U (mark_V hs),
    reverse_credit hs mark_U (mark_V hs),turn_origin,← turn_cycle (toPt (V s)) origin (toPt (B s)),
    turn_origin,upper_det,lower_det,F_value hs]
  constructor <;> ring

/-- Every positive slide in the example yields a genuine short packed
    triangle with circumradius at most two and raw area below A. -/
theorem loss_without_transfer (hs : |s| ≤ 15/100) (hp : 0 < s) :
    let a := origin
    let b := toPt (V s)
    let c := toPt (W s)
    Nonoverlap mark a b ∧ Nonoverlap mark b c ∧ Nonoverlap mark c a ∧
    0 < Heptagon.turn a b c ∧
    len a b * len b c * len c a ≤ 4 * Heptagon.turn a b c ∧
    Heptagon.turn a b c / 2 < critical := by
  dsimp only
  have ht : 0 < Heptagon.turn origin (toPt (V s)) (toPt (W s)) := by
    rw [turn_origin]; exact upper_pos hs
  obtain ⟨h₁,h₂,h₃⟩ := turn_ne ht
  refine ⟨packed hs _ (by simp [centers]) _ (by simp [centers]) h₁,
    packed hs _ (by simp [centers]) _ (by simp [centers]) h₂,
    packed hs _ (by simp [centers]) _ (by simp [centers]) h₃,ht,?_,?_⟩
  · have hc : len (toPt (W s)) origin < cut := by
      rw [len_symm]
      exact slope_short (a := 0) (b := W s) (θ := 3*t)
        (by rw [sub_zero]; exact faceP hs)
    have hp' : len (toPt (V s)) (toPt (W s)) < cut := slope_short (facep hs)
    have h := mul_le_mul
      (mul_le_mul (base_short hs).le hp'.le (len_nonneg _ _) (by norm_num [cut]))
      hc.le (len_nonneg _ _) (by norm_num [cut])
    have bound := mul_le_mul C_bounds.2.le (abs_le.mp hs).2 hp.le (by norm_num)
    unfold cut at h
    rw [turn_origin]
    linarith only [h,bound,upper_det s,gain_nonneg s,critical_bounds.1]
  · rw [turn_origin,upper_det,← upper_area hs]
    exact upper_lt hs hp

end
end Pessimal.Seven.Slide
