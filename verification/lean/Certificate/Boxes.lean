module
public import Certificate.Clip
public import Certificate.Tree

@[expose] public section

namespace Pessimal.Cert
noncomputable section

structure Feasible (oct : Bool) (v : Params) : Prop where
  lower : 579/400 ≤ v.d
  upper : v.d ≤ 9/4
  pos : 0 ≤ v.y
  order : v.y ≤ v.x
  span : v.x ≤ v.s
  /-- The closed range spare ≥ 0, enlarged by less than one unit
  of the exact quadratic numerator. -/
  spare : -1 < v.spare oct * (625*(Q:ℝ)*Q)
  eight : oct = true → 2 ≤ v.d ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 0 ∧ v.h = 0
  twelve : oct = false → v.d ≤ 2 ∧ |v.a| ≤ 1/2 ∧ |v.c| ≤ 1/2 ∧
    Corners v.s v.r v.x v.y v.a v.b ∧ Corners v.s v.r v.y v.x v.c v.h

namespace Box

structure Holds (p : Box) (v : Params) : Prop where
  d : p.d.Holds (Q*v.d)
  x : p.x.Holds (Q*v.x)
  y : p.y.Holds (Q*v.y)
  a : p.a.Holds (Q*v.a)
  b : p.b.Holds (Q*v.b)
  c : p.c.Holds (Q*v.c)
  h : p.h.Holds (Q*v.h)

variable {b : Box} {v : Params} {oct : Bool}

theorem Holds.s (h : b.Holds v) : b.s.Holds (Q*v.s) := by
  have h1 := div_mul (b.d.lo-Q) (by decide : (0:ℤ)<2)
  have h2 := mul_up (b.d.hi-Q) (by decide : (0:ℤ)<2)
  rw [Int.cast_sub,Int.cast_ofNat] at h1 h2
  dsimp only [Box.s, Params.s,Range.Holds]
  constructor <;> linarith only [h1,h2,h.d.1,h.d.2]

theorem Holds.r (h : b.Holds v) : b.r.Holds (Q*v.r) := by
  have h1 := div_mul b.d.lo (by decide : (0:ℤ)<2)
  have h2 := mul_up b.d.hi (by decide : (0:ℤ)<2)
  rw [Int.cast_ofNat] at h1 h2
  simp only [Box.r, Params.r,Range.Holds,Int.cast_sub]
  constructor <;> linarith only [h1,h2,h.d.1,h.d.2]

theorem Holds.pass (h : b.Holds v) (ok : Feasible oct v) : (b.pass oct).Holds v := by
  have ord := mul_le_mul_of_nonneg_left ok.order q_pos.le
  have hi := (mul_le_mul_of_nonneg_left ok.span q_pos.le).trans h.s.2
  have pos : (↑(0:ℤ):ℝ) ≤ Q*v.y := by rw [Int.cast_zero]; exact mul_nonneg q_pos.le ok.pos
  have hx := h.x.clip (h.y.1.trans ord) hi
  have hy := h.y.clip pos (ord.trans hx.2)
  have hx' := hx.clip (pos.trans ord) hi
  have hy' := hy.clip pos (ord.trans hx'.2)
  cases oct with
  | true => exact ⟨h.d,hx',hy',h.a,h.b,h.c,h.h⟩
  | false =>
    obtain ⟨_,_,_,h1,h2⟩ := ok.twelve rfl
    have hp := Side.Holds.turns (p:=⟨_,_,b.a,b.b⟩) ⟨hx',hy',h.a,h.b⟩ h.s h.r h1
    have hq := Side.Holds.turns (p:=⟨_,_,b.c,b.h⟩) ⟨hp.y,hp.x,h.c,h.h⟩ h.s h.r h2
    exact ⟨h.d,hq.y,hq.x,hp.a,hp.b,hq.a,hq.b⟩

theorem Holds.tight (h : b.Holds v) (ok : Feasible oct v) : (b.tight oct).Holds v :=
  (h.pass ok).pass ok

theorem Holds.nonempty (h : b.Holds v) : b.empty = false := by
  simp only [empty,h.d.nonempty,h.x.nonempty,h.y.nonempty,h.a.nonempty,
    h.b.nonempty,h.c.nonempty,h.h.nonempty,Bool.or_false]

theorem Holds.split (h : b.Holds v) (j : ℕ) : ∃ l, (b.cover j l).Holds v := by
  unfold Box.cover
  split
  · obtain ⟨l,hl⟩ := h.d.split; exact ⟨l,hl,h.x,h.y,h.a,h.b,h.c,h.h⟩
  · obtain ⟨l,hl⟩ := h.x.split; exact ⟨l,h.d,hl,h.y,h.a,h.b,h.c,h.h⟩
  · obtain ⟨l,hl⟩ := h.y.split; exact ⟨l,h.d,h.x,hl,h.a,h.b,h.c,h.h⟩
  · obtain ⟨l,hl⟩ := h.a.split; exact ⟨l,h.d,h.x,h.y,hl,h.b,h.c,h.h⟩
  · obtain ⟨l,hl⟩ := h.b.split; exact ⟨l,h.d,h.x,h.y,h.a,hl,h.c,h.h⟩
  · obtain ⟨l,hl⟩ := h.c.split; exact ⟨l,h.d,h.x,h.y,h.a,h.b,hl,h.h⟩
  · obtain ⟨l,hl⟩ := h.h.split; exact ⟨l,h.d,h.x,h.y,h.a,h.b,h.c,hl⟩

end Box

end
end Pessimal.Cert
