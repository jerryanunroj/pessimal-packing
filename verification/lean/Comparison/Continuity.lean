module

public import Comparison.Maximum
public import Packing.Continuity

@[expose] public section

/- The determinant normalization is stable under Hausdorff convergence,
in the same sense as Δ. -/
namespace Pessimal.Body
noncomputable section
open Set Metric Filter Topology

variable {K L : Set ℂ} {c : ℂ} {t : ℝ}

theorem maxDet_transfer (hK : Body K) (hL : Body L)
    (hf : MapsTo (fun x => c+t • x) K L) : t^2 * maxDet K ≤ maxDet L := by
  obtain ⟨z,hz,w,hw,he⟩ := hK.exists_maxDet
  have hd := hL.det_le_maxDet (sym_mapsTo hf hz) (sym_mapsTo hf hw)
  rw [← he]
  apply le_trans (le_of_eq _) hd
  simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

variable {ι : Type*} {l : Filter ι} {A : ι → Set ℂ}

theorem maxDet_tendsto (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0)) :
    Tendsto (fun i => maxDet (A i)) l (𝓝 (maxDet K)) := by
  obtain ⟨c,t,ht,he⟩ := hK.contractions hA h
  have h1 : Tendsto (fun i => (t i)^2 * maxDet K) l (𝓝 (maxDet K)) := by
    simpa using (ht.pow 2).mul (tendsto_const_nhds (x := maxDet K))
  have h2 : Tendsto (fun i => maxDet K / (t i)^2) l (𝓝 (maxDet K)) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := maxDet K)).div (ht.pow 2) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [he] with i hi
    exact hK.maxDet_transfer (hA i) hi.2.2.1
  · filter_upwards [he] with i hi
    rw [le_div_iff₀ (pow_pos hi.1 2),mul_comm]
    exact (hA i).maxDet_transfer hK hi.2.2.2

theorem detRatio_tendsto (hK : Body K) (hA : ∀ i, Body (A i))
    (h : Tendsto (fun i => hausdorffDist K (A i)) l (𝓝 0)) :
    Tendsto (fun i => detRatio (A i)) l (𝓝 (detRatio K)) :=
  (hK.delta_tendsto hA h).div (hK.maxDet_tendsto hA h) hK.maxDet_pos.ne'

end
end Pessimal.Body
