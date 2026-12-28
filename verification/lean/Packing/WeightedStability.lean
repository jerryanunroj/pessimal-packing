module

public import Packing.ModelIdentity
public import Packing.Taylor

@[expose] public section

/- In a neighborhood of the reference hull, every normalized vertex list
admits weights close to one giving a nonnegative weighted loss. Equality
forces every vertex to equal its reference position. -/
namespace Pessimal.Near
noncomputable section
open Heptagon Filter Topology

namespace Basis7

private theorem denominators_near :
    ∀ᶠ x in 𝓝 (0:V), ∀ i : Fin 7, (up i).f x ≠ 0 ∧ (down i).f x ≠ 0 := by
  apply eventually_all.mpr
  intro i
  have hp : (0:ℝ) < 2-c := sub_pos.mpr c_lt
  have h1 := (up i).continuous.tendsto 0
  have h2 := (down i).continuous.tendsto 0
  rw [up_zero] at h1
  rw [down_zero] at h2
  filter_upwards [h1.eventually_const_lt hp,h2.eventually_const_lt hp] with x hx hy
  exact ⟨hx.ne',hy.ne'⟩

private theorem multiplier_near :
    ∀ᶠ x in 𝓝 (0:V), ∀ i, 999/1000 ≤ multiplier x i ∧ multiplier x i ≤ 1001/1000 := by
  apply eventually_all.mpr
  intro i
  have ht := (multiplier_continuous i).tendsto 0
  rw [multiplier_zero] at ht
  filter_upwards [ht.eventually_const_lt (by norm_num : (999:ℝ)/1000 < 1),
    ht.eventually_lt_const (by norm_num : (1:ℝ) < 1001/1000)] with x hx hy
  exact ⟨hx.le,hy.le⟩

theorem weighted_near :
    ∀ᶠ x in 𝓝 (0:V), (∀ i, 999/1000 ≤ multiplier x i ∧ multiplier x i ≤ 1001/1000) ∧
      0 ≤ ∑ i, multiplier x i * loss (realize x) i ∧
      ((∑ i, multiplier x i * loss (realize x) i) = 0 → x = 0) := by
  filter_upwards [multiplier_near,denominators_near,polynomial_bound] with x hx hd hp
  refine ⟨hx,?_⟩
  let d := 2*v*u / (304192*4*(2-c)^2)
  have hpos : 0 < d := div_pos (mul_pos (mul_pos two_pos v_pos) u_pos)
    (mul_pos (by norm_num) (pow_pos (sub_pos.mpr c_lt) _))
  have he : (∑ i, multiplier x i * loss (realize x) i) = d * polynomial.f x := by
    rw [polynomial,sum7_eval,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => multiplier_identity x i (hd i).1 (hd i).2
  rw [he]
  exact ⟨mul_nonneg hpos.le hp.1,
    fun hh => hp.2 ((mul_eq_zero.mp hh).resolve_left hpos.ne')⟩

end Basis7

open Basis7 in
theorem weighted_stability :
    ∀ᶠ M in 𝓝 m, M 0 = m 0 → M 2 = m 2 → M 5 = m 5 →
      ∃ W : Fin 7 → ℝ, (∀ i, 999/1000 ≤ W i ∧ W i ≤ 1001/1000) ∧
        0 ≤ ∑ i, W i * loss M i ∧ ((∑ i, W i * loss M i) = 0 → M = m) := by
  have ht := coordinates_continuous.tendsto m
  rw [coordinates_m] at ht
  filter_upwards [ht.eventually weighted_near] with M hM h0 h2 h5
  have he := realize_coordinates h0 h2 h5
  rw [he] at hM
  refine ⟨_,hM.1,hM.2.1,?_⟩
  intro hz
  rw [hM.2.2 hz,realize_zero] at he
  exact he.symm

end
end Pessimal.Near

