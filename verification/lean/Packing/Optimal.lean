module

public import Packing.GridCompact
public import Packing.GridDirection
public import Packing.GridShrink

@[expose] public section

/- Exact double-lattice formula, including the converse cited after the
construction in Section 2. All lattices and all choices of the reflected
translate are allowed. -/
namespace Pessimal
noncomputable section
open Set Filter Topology MeasureTheory

variable {K : Set ℂ} {a b w : ℂ} {S : Set (Set ℂ)}

theorem Grid.Good.optimal (h : Grid.Good K a b w) (hK : Body K) :
    delta K ≤ |det a b| := by
  obtain ⟨x,y,t,hg,hle,hmin⟩ := h.minimize hK
  have hf : ¬ Grid.Free K x y := by
    intro hf
    obtain ⟨u,v,s,hs,hs'⟩ := hg.shrink hK hf
    exact hs'.not_ge (hmin u v s hs)
  unfold Grid.Free at hf
  push Not at hf
  obtain ⟨n,hn,hz⟩ := hf
  exact (hg.contact hK hn hz).trans hle

theorem DoubleClear.covolume (hc : DoubleClear K a b w) (hK : Body K) (hd : det a b ≠ 0) :
    4 * delta K ≤ |det a b| := by
  have h := (Grid.of_clear hK hd hc).optimal hK
  rw [show det (a/2) (b/2) = det a b / 4 by simp [det]; ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  linarith only [h]

theorem DoubleLattice.optimal_bound (h : DoubleLattice K S) (hK : Body K) (c : ℝ → ℂ) :
    densityOf S c ≤ area K / (2 * delta K) := by
  obtain ⟨a,b,w,hd,hc,rfl⟩ := h
  rw [hc.density hK hd,div_le_div_iff₀ (abs_pos.mpr hd) (mul_pos two_pos hK.delta_pos)]
  have hA : 0 ≤ area K := measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left (hc.covolume hK hd) hA]

theorem Body.doubleLattice_maximum (hK : Body K) (c : ℝ → ℂ) :
    IsGreatest {d | ∃ S, DoubleLattice K S ∧ densityOf S c = d}
      (area K / (2 * delta K)) := by
  obtain ⟨S,hs,hd⟩ := hK.deltaPacking
  refine ⟨⟨S,hs,hd c⟩,?_⟩
  rintro _ ⟨T,ht,rfl⟩
  exact ht.optimal_bound hK c

theorem Body.dlDensity_eq (hK : Body K) : dlDensity K = area K / (2 * delta K) :=
  (hK.doubleLattice_maximum (fun _ => 0)).csSup_eq

end
end Pessimal
