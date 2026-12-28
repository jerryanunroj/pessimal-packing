module
public import Certificate.Budget
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Module

@[expose] public section

namespace Pessimal.Cert
noncomputable section

/-- Coordinates and areas in checker units. -/
def scaled (v : Params) (oct : Bool) (d : ℕ → ℝ) : RealPolygon :=
  ⟨fun i => (U:ℝ) • v.point oct i, fun i => (U:ℝ) • v.edge oct i,
    fun i => UU*d i, U*v.d⟩

def centered (b : Range) (t x : ℝ) : Prop :=
  b.lo + (b.hi:ℝ) + (b.hi - (b.lo:ℝ))*t = 2*(Q*x)

theorem centered_at {b : Range} {x : ℝ} (h : b.Holds (Q*x)) :
    ∃ t, |t| ≤ 1 ∧ centered b t x := by
  rcases lt_or_eq_of_le (h.1.trans h.2) with he|he
  · let t := (2*(Q*x)-b.lo-b.hi) / ((b.hi:ℝ)-b.lo)
    have hd := sub_pos.mpr he
    refine ⟨t,?_,?_⟩
    · rw [abs_le]
      dsimp only [t]
      rw [le_div_iff₀ hd,div_le_iff₀ hd]
      constructor <;> linarith [h.1,h.2]
    · unfold centered t
      rw [mul_div_cancel₀ _ hd.ne']
      ring
  · exact ⟨0,by simp,by unfold centered; linarith [h.1,h.2]⟩

structure Coordinates (b : Box) (v : Params) (z : Dev) : Prop where
  cube : Cube z
  dd : centered b.d (z 0) v.d
  xx : centered b.x (z 1) v.x
  yy : centered b.y (z 2) v.y
  aa : centered b.a (z 3) v.a
  bb : centered b.b (z 4) v.b
  cc : centered b.c (z 5) v.c
  hh : centered b.h (z 6) v.h

variable {b : Box} {v : Params} {z : Dev}

theorem Box.Holds.coordinates (h : b.Holds v) : ∃ z, Coordinates b v z := by
  obtain ⟨D,hD,eD⟩ := centered_at h.d
  obtain ⟨x,hx,ex⟩ := centered_at h.x
  obtain ⟨y,hy,ey⟩ := centered_at h.y
  obtain ⟨a,ha,ea⟩ := centered_at h.a
  obtain ⟨t,ht,et⟩ := centered_at h.b
  obtain ⟨c,hc,ec⟩ := centered_at h.c
  obtain ⟨u,hu,eu⟩ := centered_at h.h
  let w : Dev := fun i => match i with
    | 0 => D | 1 => x | 2 => y | 3 => a | 4 => t | 5 => c | _ => u
  refine ⟨w,?_,eD,ex,ey,ea,et,ec,eu⟩
  intro i hi
  interval_cases i <;> simp only [w] <;> assumption

theorem centered.coord {I : Range} {i : ℕ} {x : ℝ} (h : centered I (z i) x) (hi : i < 7) :
    (Lin.coord I i).Has z (4*Q*x) := by
  convert Lin.at_coord z I hi using 1
  unfold centered at h
  linarith

theorem Coordinates.position (h : Coordinates b v z) (i : ℕ) (hi : i < 12) :
    (vertex12 b i).Has z ((4*(Q:ℝ)) • v.point12 i) := by
  have hd : (Lin.halfCoord b.d 0).Has z (2*(Q*v.d)) := by
    have hh := Lin.at_halfCoord z b.d (i:=0) (by decide)
    rwa [show (b.d.lo + (b.d.hi:ℝ)) + (b.d.hi - (b.d.lo:ℝ)) * z 0 = _ from h.dd] at hh
  have hx := h.xx.coord (by decide)
  have hy := h.yy.coord (by decide)
  have ha := h.aa.coord (by decide)
  have hb := h.bb.coord (by decide)
  have hc := h.cc.coord (by decide)
  have hh := h.hh.coord (by decide)
  have hH := Lin.at_const z (2*Q)
  have hO := Lin.at_const z (4*Q)
  interval_cases i <;> simp only [vertex12, Params.point12] <;> constructor
  · convert ha.neg using 1; simp
  · convert hO.neg.sub hb using 1; simp; ring
  · convert hH using 1; simp; ring
  · convert hd.neg using 1; simp; ring
  · convert hx.add hd using 1; simp; ring
  · convert hy.sub hH using 1; simp; ring
  · convert (hx.add hh).add hO using 1; simp; ring
  · convert hy.add hc using 1; simp; ring
  · convert hx.add hd using 1; simp; ring
  · convert hy.add hH using 1; simp; ring
  · convert hH using 1; simp; ring
  · convert hd using 1; simp; ring
  · convert ha.neg using 1; simp
  · convert hO.sub hb using 1; simp; ring
  · convert hH.neg using 1; simp; ring
  · convert hd using 1; simp; ring
  · convert hx.sub hd using 1; simp; ring
  · convert hy.add hH using 1; simp; ring
  · convert (hx.add hh).sub hO using 1; simp; ring
  · convert hy.add hc using 1; simp; ring
  · convert hx.sub hd using 1; simp; ring
  · convert hy.sub hH using 1; simp; ring
  · convert hH.neg using 1; simp; ring
  · convert hd.neg using 1; simp; ring


theorem Coordinates.polygon (h : Coordinates b v z) (oct : Bool) (d : ℕ → ℝ) :
    Polygon.Represents ⟨oct,b⟩ (scaled v oct d) z := by
  let g := Polygon.mk oct b
  have hp (i : ℕ) (hi : i < g.n) : (g.pt i).Has z ((4*(Q:ℝ)) • v.point oct i) := by
    apply h.position
    cases oct <;> simp [g,Polygon.n,nverts] at hi ⊢ <;> omega
  have he (i : ℕ) (hi : i < g.n) : (g.edge i).Has z ((4*(Q:ℝ)) • v.edge oct i) := by
    rw [Params.edge,smul_sub]
    exact (hp (g.next i) (g.next_lt i)).sub (hp i hi)
  have hp' (i : ℕ) (hi : i < g.n) : (g.p i).Has z ((U:ℝ) • v.point oct i) := by
    convert! (hp i hi).mul (2*G) using 1
    rw [smul_smul,u_eq]
    push_cast
    congr 1
    ring
  refine ⟨h.cube,hp',?_,?_,?_,?_⟩
  · intro i hi
    change (g.e i).Has z ((U:ℝ) • v.edge oct i)
    convert! (he i hi).mul (2*G) using 1
    rw [smul_smul,u_eq]
    push_cast
    congr 1
    ring
  · change g.D.Has z ((U:ℝ)*v.d)
    convert! (h.dd.coord (by decide)).mul (2*G) using 1
    rw [u_eq]
    push_cast
    ring
  · intro i hi f
    convert! (hp' i hi).add ((he i hi).mul (2*f)) using 1
    simp only [scaled,smul_smul,Int.cast_mul,Int.cast_ofNat]
    suffices ht : (f:ℝ)/G*U = 2*f*(4*(Q:ℝ)) by rw [ht]
    rw [u_eq]
    have := g_pos.ne'
    field_simp
    ring
  · intro i hi k hk t
    convert! (((hp i hi).sub (hp k hk)).mul G).add ((he i hi).mul t) using 1
    simp only [scaled,RealPolygon.test,smul_smul,smul_add,smul_sub]
    have hh : (1/2:ℝ)*((t:ℝ)/G*U) = (t:ℝ)*(4*(Q:ℝ)) := by
      rw [u_eq]
      have := g_pos.ne'
      field_simp
      ring
    rw [hh,u_eq]
    module

end
end Pessimal.Cert
