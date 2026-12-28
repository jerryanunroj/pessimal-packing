module
public import Certificate.Roof
public import Packing.Strict

@[expose] public section

namespace Pessimal.Cert
noncomputable section
open Set

variable {K : Set ℂ}

/-- Extend a given nonzero segment along its ray. The two half-length
    chords are supplied in the original body, with no polygonality or
    smoothness assumption. -/
theorem longer {D : ℝ} (hK : Body K) (hc : ChordBound K D) (hD : 0 ≤ D)
    {X p : ℂ} (hx : Seg K X p) (h0 : X ≠ 0) :
    ∃ (μ : ℝ) (y z a : ℂ), 1 ≤ μ ∧ Seg K ((μ/2) • X) y ∧ Seg K ((μ/2) • X) z ∧
      Seg K (μ • X) a ∧ 2*D*(2-μ) ≤ det X (y-z) := by
  let x := (1/2:ℝ) • X
  have h2 : 2*x = X := by simp only [x,Complex.real_smul]; push_cast; ring
  have hne : x ≠ 0 := by rintro ex; exact h0 (h2.symm.trans (by rw [ex,mul_zero]))
  have hm : x ∈ sym K := ⟨_,hx.2,_,hx.1,by rw [add_sub_cancel_left,h2]⟩
  let μ := (gauge (sym K) x)⁻¹
  have hμ : 1 ≤ μ := (one_le_inv₀ (hK.sym_gauge_pos hne)).mpr (gauge_le_one_of_mem hm)
  have hj : μ • x ∈ frontier (sym K) := hK.sym_radial hne
  obtain ⟨b,hb,a,ha,e⟩ := hK.sym_closed.frontier_subset hj
  have hw : μ • x = (μ/2) • X := by dsimp only [x]; rw [smul_smul,mul_one_div]
  obtain ⟨y,z,hy,hz,he⟩ := hc _ hj
  rw [hw] at hy hz he
  refine ⟨μ,y,z,a,hμ,hy,hz,⟨ha,?_⟩,?_⟩
  · have e' : b - a = μ • X := by
      rw [e,← h2,Complex.real_smul,Complex.real_smul]
      ring
    rwa [← e',add_sub_cancel]
  · rw [smul_det] at he
    apply le_of_mul_le_mul_left _ (show 0 < μ by linarith)
    linarith only [he,mul_nonneg hD (sq_nonneg (μ-1))]

def CapSupports (K : Set ℂ) (oct : Bool) (v : Params) (d : ℕ → ℝ) : Prop :=
  ∀ i < nverts oct, ∀ z ∈ K, det (z - v.point oct i) (v.edge oct i) ≤ d i

variable {oct : Bool} {v : Params} {d : ℕ → ℝ}

theorem CapSupports.scaled_support (h : CapSupports K oct v d) {p : ℂ} (hp : p ∈ K) :
    (scaled v oct d).support (nverts oct) ((U:ℝ) • p) := by
  intro j hj
  dsimp only [scaled]
  rw [← smul_sub,scale_det]
  exact mul_le_mul_of_nonneg_left (h j hj p hp) uu_pos.le

theorem CapSupports.at_end (h : CapSupports K oct v d) {p X : ℂ} {t : ℝ} (hp : Seg K (t • X) p) :
    (scaled v oct d).support (nverts oct) ((U:ℝ) • p + t • ((U:ℝ) • X)) := by
  rw [smul_comm t,← smul_add]
  exact h.scaled_support hp.2

namespace Marked

theorem chord_test (h : Marked K oct v) (sup : CapSupports K oct v d) {X p : ℂ}
    (hp : Seg K X p) (h0 : X ≠ 0) :
    (scaled v oct d).need (nverts oct) ((U:ℝ) • X) := by
  obtain ⟨μ,y,z,a,hμ,hy,hz,ha,he⟩ :=
    longer h.body h.chord (by linarith [h.one_lt]) hp h0
  refine ⟨μ,(U:ℝ) • y,(U:ℝ) • z,(U:ℝ) • a,hμ,
    sup.scaled_support hy.1,sup.at_end hy,sup.scaled_support hz.1,
    sup.at_end hz,sup.scaled_support ha.1,sup.at_end ha,?_⟩
  rw [← smul_sub,scale_det]
  have ht : (scaled v oct d).target = UU*v.d := by
    rw [RealPolygon.target,scaled,uu_eq]
    dsimp only
    ring
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left he uu_pos.le]

theorem chords (h : Marked K oct v) (sup : CapSupports K oct v d)
    {i k : ℕ} (hi : i < nverts oct) (hk : k < nverts oct)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hw : 0 < det ((scaled v oct d).test i k t) ((scaled v oct d).edge i)) :
    (scaled v oct d).need (nverts oct) ((scaled v oct d).test i k t) := by
  let X := v.point oct i - v.point oct k + t • v.edge oct i
  have he : (scaled v oct d).test i k t = (U:ℝ) • X := by
    simp only [RealPolygon.test,scaled,X,smul_sub,smul_add,smul_comm t (U:ℝ)]
  rw [he] at hw ⊢
  have h0 : X ≠ 0 := by
    intro hx
    rw [hx,smul_zero,zero_det] at hw
    exact lt_irrefl _ hw
  have mem (j : ℕ) (hj : j < nverts oct) := h.body.compact.isClosed.frontier_subset (h.vertex j hj)
  apply h.chord_test sup (p:=v.point oct k) _ h0
  refine ⟨mem k hk,?_⟩
  have hj := (cycle hi).2.1
  rw [show v.point oct k + X = v.point oct i + t • v.edge oct i by unfold X; abel]
  exact h.body.convex.add_smul_sub_mem (mem i hi) (mem _ hj) ht

theorem legal (h : Marked K oct v) (sup : CapSupports K oct v d) (top : Tops oct v d)
    (hd : ∀ i < nverts oct, 0 ≤ d i) :
    (scaled v oct d).Legal (nverts oct) where
  edge := by intro i _; simp only [scaled, Params.edge,smul_sub]
  cap i hi := mul_nonneg uu_pos.le (hd i hi)
  single _ hi := h.roof top hi
  chords _ hi _ hk _ ht := h.chords sup hi hk ht

end Marked
end
end Pessimal.Cert
