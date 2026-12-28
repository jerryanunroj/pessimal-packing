module

public import Heptagon.LongGeometry

@[expose] public section

namespace Heptagon
noncomputable section

/-- The second and third arguments are the lengths of the other sides.
    The final argument is the short-edge credit on the directed side. -/
def transfer (l a b f : ℝ) :=
  if l < cut then f else if l < long then 0 else
    if a^2+b^2 < l^2 then toll else -toll

theorem pair_sum {l a b c d f g : ℝ} (rev : f+g = 0)
    (del : ¬(a^2+b^2 < l^2 ∧ c^2+d^2 < l^2)) :
    transfer l a b f + transfer l c d g ≤ 0 := by
  unfold transfer toll
  split
  · exact rev.le
  split
  · norm_num
  split
  next h =>
    rw [ite_eq_right (fun hc => del ⟨h,hc⟩)]
    norm_num
  split <;> norm_num

theorem cap_pos {l : ℝ} (h : m ≤ l) : 0 ≤ cap l := by
  have hh := pow_le_pow_left₀ (by linarith [m_lo]) h 2
  exact le_min (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr hh))

theorem transfer_short {l a b f : ℝ} (lo : m ≤ l) (hi : l < long)
    (hf : l < cut → |f| ≤ cap l) :
    -cap l ≤ transfer l a b f ∧ -(17/250) ≤ transfer l a b f := by
  have h : -cap l ≤ transfer l a b f := by
    unfold transfer
    split
    next e => exact (abs_le.mp (hf e)).1
    exact neg_nonpos.mpr (cap_pos lo)
  exact ⟨h,(neg_le_neg (min_le_left _ _)).trans h⟩

theorem long_small {l a b f : ℝ} (h : long ≤ l) (ha : l^2 ≤ a^2+b^2) :
    transfer l a b f = -toll := by
  have hl : cut ≤ l := (by norm_num [long,cut] : cut ≤ long).trans h
  rw [transfer,ite_eq_right hl.not_gt,ite_eq_right h.not_gt,ite_eq_right ha.not_gt]

theorem long_big {l a b f : ℝ} (h : long ≤ l) (ha : a^2+b^2 < l^2) :
    transfer l a b f = toll := by
  have hl : cut ≤ l := (by norm_num [long,cut] : cut ≤ long).trans h
  rw [transfer,ite_eq_right hl.not_gt,ite_eq_right h.not_gt,ite_eq_left ha]

theorem long_triangle {s r l K fs fr fl : ℝ} (h : MetricData s r l K)
    (hl : cut ≤ l) (hs : s < cut → |fs| ≤ cap s) (hr : r < cut → |fr| ≤ cap r) :
    critical < K+transfer s r l fs + transfer r s l fr + transfer l s r fl := by
  have hs' : s^2 ≤ r^2+l^2 := by linarith [h.ord1,sq_nonneg l]
  have hr' : r^2 ≤ s^2+l^2 := by linarith [h.ord2,sq_nonneg s]
  have hslo := h.smallest
  have hrlo := h.smallest.trans h.order1
  have enough := top_gt
  apply enough.trans_le
  rcases lt_or_ge l long with lmed|llong
  · have e0 := (transfer_short (a:=r) (b:=l) hslo (h.order1.trans_lt
      (h.order2.trans_lt lmed)) hs).1
    have e1 := (transfer_short (a:=s) (b:=l) hrlo (h.order2.trans_lt lmed) hr).1
    have e2 : transfer l s r fl = 0 := by rw [transfer,ite_eq_right hl.not_gt,ite_eq_left lmed]
    linarith [h.medium hl lmed.le]
  rcases le_or_gt (l^2) (s^2+r^2) with acute|obt
  · rw [long_small llong acute]
    rcases lt_or_ge r long with rmed|rlong
    · have e0 := (transfer_short (a:=r) (b:=l) hslo (h.order1.trans_lt rmed) hs).2
      have e1 := (transfer_short (a:=s) (b:=l) hrlo rmed hr).2
      unfold toll top
      linarith [h.single_acute llong acute]
    rw [long_small rlong hr']
    rcases lt_or_ge s long with smed|slong
    · have e0 := (transfer_short (a:=r) (b:=l) hslo smed hs).2
      unfold toll top
      linarith [h.two_acute rlong acute]
    rw [long_small slong hs']
    unfold toll top
    linarith [h.three_acute slong acute]
  · rw [long_big llong obt]
    rcases lt_or_ge r long with rmed|rlong
    · have e0 := (transfer_short (a:=r) (b:=l) hslo (h.order1.trans_lt rmed) hs).1
      have e1 := (transfer_short (a:=s) (b:=l) hrlo rmed hr).1
      linarith [h.single_obtuse llong]
    obtain ⟨hsm,hK⟩ := h.two_obtuse rlong obt
    have e0 := (transfer_short (a:=r) (b:=l) hslo hsm hs).2
    rw [long_small rlong hr']
    unfold toll top
    linarith

end
end Heptagon
