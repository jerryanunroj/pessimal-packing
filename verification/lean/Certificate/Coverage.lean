module

public import Certificate.Dual

@[expose] public section

namespace Pessimal.Cert
noncomputable section
open Finset

variable {oct : Bool} {v : Params} {d : ℕ → ℝ}

namespace WeightedBox

theorem lower (u : WeightedBox oct) {B : ℝ} (dual : B*u.peak < u.value)
    (hb : u.box.Holds v)
    (legal : (scaled v oct d).Legal (nverts oct)) :
    B < ∑ i ∈ range (nverts oct), d i := by
  by_contra! hc
  rw [Finset.sum_range] at hc
  rw [u.peak_eq,u.value_eq] at dual
  refine Tests.exclusion u.weights_nonneg dual
    ⟨fun j => d j,fun j => ?_,hc,u.valid_rows hb legal⟩
  exact nonneg_of_mul_nonneg_right (legal.cap j j.isLt) uu_pos

theorem excludes (u : WeightedBox oct) (hb : u.box.Holds v)
    (legal : (scaled v oct d).Legal (nverts oct)) :
    u.bound < ∑ i ∈ range (nverts oct), d i :=
  u.lower u.dual hb legal

end WeightedBox

theorem Verified.cap_lower (checked : Verified) (ok : Feasible oct v)
    (legal : (scaled v oct d).Legal (nverts oct)) :
    v.spare oct < ∑ i ∈ range (nverts oct), d i := by
  obtain ⟨_,cover⟩ := checked.finite_coverage oct
  obtain ⟨u,_,hu⟩ := cover v ok
  exact (u.spare_le hu).trans_lt (u.excludes hu legal)

end
end Pessimal.Cert
