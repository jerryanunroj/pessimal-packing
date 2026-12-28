module

public import Packing.Continuity

@[expose] public section

namespace Pessimal
noncomputable section
open Set Metric Filter Topology

/-- The radial function of the central symmetral, on unit directions. -/
def radial (K : Set ℂ) (x : ℂ) := (gauge (sym K) x)⁻¹

variable {K L : Set ℂ} {c x : ℂ} {t : ℝ}

theorem Body.radial_pos (hK : Body K) (hx : x ≠ 0) : 0 < radial K x :=
  inv_pos.mpr (hK.sym_gauge_pos hx)

theorem Body.radial_transfer (hK : Body K) (hL : Body L)
    (hf : MapsTo (fun z => c+t • z) K L) (ht : 0 < t) (hx : x ≠ 0) :
    t*radial K x ≤ radial L x := by
  have hw : radial K x • x ∈ sym K := hK.sym_closed.frontier_subset (hK.sym_radial hx)
  have hg := gauge_le_one_of_mem (sym_mapsTo hf hw)
  dsimp only at hg
  rw [smul_smul,gauge_smul_of_nonneg (mul_pos ht (hK.radial_pos hx)).le,
    smul_eq_mul] at hg
  change t*radial K x ≤ (gauge (sym L) x)⁻¹
  rw [← one_div,le_div_iff₀ (hL.sym_gauge_pos hx)]
  exact hg

theorem Body.radial_uniform {ι : Type*} {l : Filter ι} {A : ι → Set ℂ}
    (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0)) :
    TendstoUniformlyOn (fun i => radial (A i)) (radial K) l (sphere 0 1) := by
  obtain ⟨c,t,ht,he⟩ := hK.contractions hA h
  obtain ⟨C,hC⟩ := hK.sym_compact.isBounded.subset_closedBall 0
  have ht1 : Tendsto (fun i => (1-t i)*C) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul (tendsto_const_nhds (x := C))
  have ht2 : Tendsto (fun i => (1-t i)*C / t i) l (𝓝 0) := by
    simpa [Pi.div_def] using ht1.div ht (by norm_num)
  apply tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [he,ht1.eventually_lt_const hε,ht2.eventually_lt_const hε] with i hi h1 h2 x hx
  rw [mem_sphere,dist_zero_right] at hx
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have hb := hC (hK.sym_closed.frontier_subset (hK.sym_radial hx'))
  change radial K x • x ∈ closedBall 0 C at hb
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (hK.radial_pos hx').le,
    hx,mul_one] at hb
  have h1' := hK.radial_transfer (hA i) hi.2.2.1 hi.1 hx'
  have h2' := (hA i).radial_transfer hK hi.2.2.2 hi.1 hx'
  have h3 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hi.2.1)
  change (1-t i)*radial K x ≤ (1-t i)*C at h3
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hi.1.le
    rw [div_lt_iff₀ hi.1] at h2
    linarith
  · linarith

end
end Pessimal

