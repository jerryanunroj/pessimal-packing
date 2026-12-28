module

public import Universal.Chains
public import Certificate.Geometry
import Mathlib.Tactic.IntervalCases

@[expose] public section

/- Convert the two inscribed rectangles to the marked octagon or
dodecagon used in the finite certificate. -/
namespace Pessimal
noncomputable section
open Set Cert Rows

variable {K : Set ℂ} {v : Params} {R : ℝ}

namespace Layout

theorem unit_rows (h : Layout R K v.d v.x v.y) :
    Horiz K (v.point12 11) (v.point12 1) ∧ Horiz K (v.point12 7) (v.point12 5) := by
  constructor
  · simpa only [Params.point12,zero_add,zero_sub,neg_div] using h.fst.lower zero_lt_one
  · simpa only [Params.point12,zero_add,zero_sub,neg_div] using h.fst.upper zero_lt_one

theorem rows8 (h : Layout R K v.d v.x v.y) :
    Chain K 8 3 (v.point true) alt8 := by
  have hd := zero_lt_one.trans h.one_lt
  have hgap := abs_lt.mp h.gaps.2
  refine ⟨h.body,h.strict,?_,alt8_internal,alt8_cover,?_⟩
  · intro i hi
    interval_cases i
    · exact Or.inl (h.unit_rows (v := v)).1
    · exact Or.inl (h.snd.lower hd)
    · exact Or.inl (h.snd.upper hd)
    · exact Or.inl (h.unit_rows (v := v)).2
  · intro i hi
    interval_cases i
    · change -v.d/2 < v.y-1/2
      linarith [hgap.1]
    · change v.y-1/2 < v.y+1/2
      linarith
    · change v.y+1/2 < v.d/2
      linarith [hgap.2]

theorem rows12 (h : Layout R K v.d v.x v.y)
    (hb : |v.b| < v.r) (hc : |v.c| < 1/2)
    (h0 : v.point12 0 ∈ frontier K) (h6 : v.point12 6 ∈ frontier K)
    (h3 : Horiz K (v.point12 9) (v.point12 3)) :
    Chain K 12 6 (v.point false) alt12 := by
  have hd := zero_lt_one.trans h.one_lt
  have hgap := abs_lt.mp h.gaps.2
  obtain ⟨hb1,hb2⟩ := abs_lt.mp hb
  unfold Params.r at hb1 hb2
  obtain ⟨hc1,hc2⟩ := abs_lt.mp hc
  refine ⟨h.body,h.strict,?_,alt12_internal,alt12_cover,?_⟩
  · intro i hi
    interval_cases i
    · exact Or.inr ⟨rfl,h0⟩
    · exact Or.inl (h.unit_rows (v := v)).1
    · exact Or.inl (h.snd.lower hd)
    · exact Or.inl h3
    · exact Or.inl (h.snd.upper hd)
    · exact Or.inl (h.unit_rows (v := v)).2
    · exact Or.inr ⟨rfl,h6⟩
  · intro i hi
    interval_cases i
    · change -1-v.b < -v.d/2
      linarith
    · change -v.d/2 < v.y-1/2
      linarith [hgap.1]
    · change v.y-1/2 < v.y+v.c
      linarith
    · change v.y+v.c < v.y+1/2
      linarith
    · change v.y+1/2 < v.d/2
      linarith [hgap.2]
    · change v.d/2 < 1-v.b
      linarith

theorem marked8 (h : Layout R K v.d v.x v.y) (hy : 0 ≤ v.y) (hx : v.y ≤ v.x)
    (h8 : 2 ≤ v.d ∧ v.a = 0 ∧ v.b = 0 ∧ v.c = 0 ∧ v.h = 0) :
    Marked K true v := by
  have hr := h.rows8 (v := v)
  exact ⟨h.body,h.strict,h.chord,h.one_lt,hy,hx,
    (le_abs_self _).trans h.gaps.1.le,fun _ => h8,by simp,
    fun _ hi => hr.vertex hi,hr.oriented8⟩

theorem marked12 (h : Layout R K v.d v.x v.y) (hy : 0 ≤ v.y) (hx : v.y ≤ v.x)
    (hd : v.d < 2) (ha : |v.a| < 1/2) (hb : |v.b| < v.r)
    (hc : |v.c| < 1/2) (hh : |v.h| < v.r)
    (h0 : v.point12 0 ∈ frontier K) (h6 : v.point12 6 ∈ frontier K)
    (h3 : Horiz K (v.point12 9) (v.point12 3)) :
    Marked K false v := by
  have hr := h.rows12 (v := v) hb hc h0 h6 h3
  exact ⟨h.body,h.strict,h.chord,h.one_lt,hy,hx,
    (le_abs_self _).trans h.gaps.1.le,by simp,fun _ => ⟨hd,ha.le,hb.le,hc.le,hh.le⟩,
    fun _ hi => hr.vertex hi,hr.oriented12⟩

end Layout

/-- A strictly convex counterexample supplies precisely the geometric
hypotheses used by the cap and interval arguments. -/
theorem Body.exists_marked (hK : Body K) (hs : StrictConvex ℝ K)
    (hR : R ≤ 2) (h : area K < R * delta K) :
    ∃ (L : Set ℂ) (oct : Bool) (v : Cert.Params), Cert.Marked L oct v ∧ area L < R * v.d := by
  obtain ⟨L,D,x,y,hL,hy,hx⟩ := hK.layout hs hR h
  rcases lt_or_ge D 2 with hd | hd
  · obtain ⟨a,b,ha,hb,h0,h6⟩ := hL.extra_vertical hd
    obtain ⟨c,g,hc,hg,h3⟩ := hL.extra_horizontal hd
    let v : Params := ⟨D,x,y,a,b,c,g⟩
    exact ⟨L,false,v,Layout.marked12 (v := v) hL hy hx hd ha hb hc hg h0 h6 h3,hL.small⟩
  · let v : Params := ⟨D,x,y,0,0,0,0⟩
    exact ⟨L,true,v,Layout.marked8 (v := v) hL hy hx ⟨hd,rfl,rfl,rfl,rfl⟩,hL.small⟩

end
end Pessimal
