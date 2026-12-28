module

public import Certificate.Statement
public import Certificate.Chord
public import Universal.PolygonBound
public import Packing.Outer

@[expose] public section

/- The proof of Theorem 2 given Lemma 12. It uses only the real
inequalities of the finite lemma. No tree or search assumption occurs. -/
namespace Pessimal.Cert
noncomputable section
open Set

def ClosedCoverage : Prop :=
  ∀ oct, ∃ boxes : List Box, (∀ b ∈ boxes, b.hasRows oct) ∧
    ∀ p, parameterRange oct p → ∃ b ∈ boxes, b.Holds p

theorem Verified.coverage (checked : Verified) : ClosedCoverage :=
  checked.closed_coverage

theorem Marked.cap_vector {K : Set ℂ} {oct : Bool} {v : Params} (h : Marked K oct v) :
    ∃ d : ℕ → ℝ, (∀ i < nverts oct, 0 ≤ d i) ∧ (scaled v oct d).Legal (nverts oct) ∧
      (∑ i ∈ Finset.range (nverts oct), d i) + v.poly oct ≤ 2 * area K := by
  obtain ⟨d,hd,sup,top,bound⟩ := h.caps
  refine ⟨d,hd,h.legal sup ?_ hd,bound⟩
  intro i hi
  obtain ⟨z,_,hz,hz'⟩ := top i hi
  exact ⟨z,hz,hz'⟩

theorem ClosedCoverage.area_bound (finite : ClosedCoverage) (K : Set ℂ) (hK : Body K) :
    44/25 * delta K ≤ area K := by
  refine universal_from_strict_outer ?_ K hK
  intro L hL hs
  by_contra! small
  obtain ⟨M,oct,v,h,sm⟩ := hL.exists_marked hs (by norm_num : (44:ℝ)/25 ≤ 2) small
  have hpos := (h.strict_range (by linarith only [sm])).2.2
  have good : parameterRange oct v :=
    range_iff.mpr ⟨h.feasible (by
      have hp : 0 < v.spare oct * (625*(Q:ℝ)*Q) := mul_pos hpos (by norm_num [Q])
      linarith only [hp]),hpos.le⟩
  obtain ⟨boxes,rows,cover⟩ := finite oct
  obtain ⟨b,hb,hit⟩ := cover v good
  obtain ⟨e,N,w,r,m,_,hw,strict,valid⟩ := rows b hb
  obtain ⟨he,hr⟩ := valid v hit
  obtain ⟨d,hd,legal,bound⟩ := h.cap_vector
  refine Tests.exclusion hw strict ⟨fun j => d j,fun j => hd j j.isLt,?_,hr d legal⟩
  rw [Finset.sum_range] at bound
  unfold Params.spare at he
  linarith only [bound,sm,he]

end
end Pessimal.Cert
