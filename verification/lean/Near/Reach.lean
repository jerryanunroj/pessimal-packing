module

public import Near.Fan
public import Mathlib.Analysis.Convex.Gauge

@[expose] public section

/- Boundary samples on a fixed list of rays and the two adjacent
coordinate functionals on each sector. -/
namespace Pessimal.Near
noncomputable section
open Set Filter Topology

variable {K : Set ℂ} {M : Shape} {a b s t : ℝ} {g : Heights}

theorem knot_mem (hk : 0 < a ∧ a < b ∧ b < 1/2) (j : Fin 5) :
    knot a b j ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨ha,hb,hb'⟩ := hk
  fin_cases j
  · change a ∈ Ioo (0:ℝ) 1; constructor <;> linarith
  · change b ∈ Ioo (0:ℝ) 1; constructor <;> linarith
  · change (1:ℝ)/2 ∈ Ioo (0:ℝ) 1; constructor <;> linarith
  · change 1-b ∈ Ioo (0:ℝ) 1; constructor <;> linarith
  · change 1-a ∈ Ioo (0:ℝ) 1; constructor <;> linarith

theorem ray_det_right (M : Shape) (i : Fin 7) (t : ℝ) :
    det (ray M i t) (M (i+1)) = base M i * (1-t) := by
  simp only [ray,mix,base,det,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]; ring

theorem ray_det_left (M : Shape) (i : Fin 7) (t : ℝ) :
    det (M i) (ray M i t) = base M i * t := by
  simp only [ray,mix,base,det,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]; ring

theorem ray_det_side (M : Shape) (i : Fin 7) (t : ℝ) :
    det (ray M i t) (side M i) = base M i := by
  simp only [ray,mix,side,base,det,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring

theorem Ordered.ray_ne (ho : Ordered M) (i : Fin 7) (t : ℝ) : ray M i t ≠ 0 := by
  intro he
  have h := ray_det_side M i t
  rw [he] at h
  exact (ho i).1.ne (by simpa [det] using h)

theorem Ordered.interior_of_points (ho : Ordered M) (hK : Body K) (hp : ∀ i, M i ∈ K) :
    (0:ℂ) ∈ interior K :=
  interior_mono (convexHull_min (range_subset_iff.mpr hp) hK.convex) ho.center

theorem exists_traced (hK : Body K) (hp : ∀ i, M i ∈ K) (ho : Ordered M)
    (hk : 0 < a ∧ a < b ∧ b < 1/2) : ∃ g, Traced K M a b g := by
  let z (i : Fin 7) (j : Fin 5) := ray M i (knot a b j)
  have hn := mem_interior_iff_mem_nhds.mp (ho.interior_of_points hK hp)
  have hz (i : Fin 7) (j : Fin 5) : z i j ∈ K :=
    hK.convex (hp i) (hp (i+1)) (sub_nonneg.mpr (knot_mem hk j).2.le)
      (knot_mem hk j).1.le (sub_add_cancel _ _)
  have hg (i : Fin 7) (j : Fin 5) : 0 < gauge K (z i j) :=
    (gauge_pos (absorbent_nhds_zero hn)
      ((NormedSpace.isVonNBounded_iff ℝ).mpr hK.compact.isBounded)).mpr (ho.ray_ne i _)
  let g := fun i j => (gauge K (z i j))⁻¹ - 1
  refine ⟨g,hK,hp,ho,hk,fun i j =>
    sub_nonneg.mpr ((one_le_inv₀ (hg i j)).mpr (gauge_le_one_of_mem (hz i j))),?_⟩
  intro i j
  change (1 + ((gauge K (z i j))⁻¹ - 1)) • z i j ∈ frontier K
  rw [add_sub_cancel,gauge_eq_one_iff_mem_frontier hK.convex hn |>.symm,
    gauge_smul_of_nonneg (inv_nonneg.mpr (hg i j).le),smul_eq_mul,
    inv_mul_cancel₀ (hg i j).ne']

def reach (M : Shape) (i : Fin 7) (t : ℝ) (x : ℂ) : ℝ :=
  max 0 (max (det x (M (i+1)) / (base M i * (1-t))) (det (M i) x / (base M i * t)))

theorem reach_nonneg (M : Shape) (i : Fin 7) (t : ℝ) (x : ℂ) : 0 ≤ reach M i t x :=
  le_max_left _ _

theorem reach_ray (ho : Ordered M) (i : Fin 7) (ht : t ∈ Ioo (0:ℝ) 1) :
    reach M i t (ray M i t) = 1 := by
  rw [reach,ray_det_right,ray_det_left,div_self (mul_pos (ho i).1 (sub_pos.mpr ht.2)).ne',
    div_self (mul_pos (ho i).1 ht.1).ne',max_self,max_eq_right zero_le_one]

theorem reach_tendsto {α : Type*} {l : Filter α}
    {f : α → Shape} {T : α → ℝ} {X : α → ℂ} {x : ℂ}
    (ho : Ordered M) (i : Fin 7) (ht : t ∈ Ioo (0:ℝ) 1)
    (hf : Tendsto f l (𝓝 M)) (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun n => reach (f n) i (T n) (X n)) l (𝓝 (reach M i t x)) := by
  have hd {u v : ℂ} {U V : α → ℂ} (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v)) :
      Tendsto (fun n => det (U n) (V n)) l (𝓝 (det u v)) :=
    (show Continuous (fun z : ℂ × ℂ => det z.1 z.2) by unfold det; fun_prop).continuousAt.tendsto.comp
      (hu.prodMk_nhds hv)
  have hb : Tendsto (fun n => base (f n) i) l (𝓝 (base M i)) :=
    hd (hf.apply_nhds i) (hf.apply_nhds (i+1))
  exact tendsto_const_nhds.max
    (((hd hX (hf.apply_nhds (i+1))).div (hb.mul (tendsto_const_nhds.sub hT))
      (mul_pos (ho i).1 (sub_pos.mpr ht.2)).ne').max
      ((hd (hf.apply_nhds i) hX).div (hb.mul hT) (mul_pos (ho i).1 ht.1).ne'))

theorem reach_tendsto_ray {α : Type*} {l : Filter α}
    {f : α → Shape} {T : α → ℝ} {X : α → ℂ}
    (ho : Ordered M) (i : Fin 7) (ht : t ∈ Ioo (0:ℝ) 1)
    (hf : Tendsto f l (𝓝 M)) (hT : Tendsto T l (𝓝 t))
    (hX : Tendsto X l (𝓝 (ray M i t))) :
    Tendsto (fun n => reach (f n) i (T n) (X n)) l (𝓝 1) := by
  simpa only [reach_ray ho i ht] using reach_tendsto ho i ht hf hT hX

end
end Pessimal.Near

