module

public import Comparison.Bound
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/- Unit disk. All half-chord directions give the same value, so the
comparison has a concrete example with ratio strictly above one. -/
namespace Pessimal.Comparison.Disk
noncomputable section
open Set Metric Complex MeasureTheory
open scoped ComplexConjugate

variable {z p q : ℂ}

def disk := closedBall (0:ℂ) 1

theorem mem_iff : z ∈ disk ↔ ‖z‖ ≤ 1 := by simp [disk,mem_closedBall]

theorem body : Body disk where
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  interior_nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩

theorem sym_eq : sym disk = disk := by
  ext z
  rw [mem_iff]
  constructor
  · rintro ⟨p,hp,q,hq,he⟩
    have hu := norm_sub_le p q
    rw [he,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hu
    linarith only [hu,mem_iff.mp hp,mem_iff.mp hq]
  · intro hz
    exact ⟨z,mem_iff.mpr hz,-z,mem_iff.mpr (by simpa),by ring⟩

theorem frontier_iff : z ∈ frontier (sym disk) ↔ ‖z‖ = 1 := by
  rw [sym_eq,disk,frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right]

theorem maxDet_eq : maxDet disk = 1 := by
  obtain ⟨p,hp,q,hq,he⟩ := body.exists_maxDet
  rw [sym_eq,mem_iff] at hp hq
  have hi : det p q ≤ ‖conj p*q‖ := by
    apply le_trans _ (Complex.im_le_norm _)
    simp only [det,mul_im,conj_re,conj_im]
    exact le_of_eq (by ring)
  rw [norm_mul,norm_conj,he] at hi
  apply le_antisymm (hi.trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans hp))
  have h1 : (1:ℂ) ∈ sym disk := by simp [sym_eq,mem_iff]
  have h2 : I ∈ sym disk := by simp [sym_eq,mem_iff]
  simpa [det] using body.det_le_maxDet h1 h2

theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm,normSq_apply,pow_two,pow_two]

theorem norm_eq (hz : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have h := (norm_sq z).trans hz
  nlinarith only [norm_nonneg z,h]

theorem det_mul (hz : ‖z‖ = 1) (p q : ℂ) : det (z*p) (z*q) = det p q := by
  have he : z.re^2+z.im^2 = 1 := by rw [← norm_sq,hz,one_pow]
  calc
    _ = (z.re^2+z.im^2)*det p q := by simp only [det,mul_re,mul_im]; ring
    _ = _ := by rw [he,one_mul]

theorem seg_mul (hz : ‖z‖ = 1) (h : Seg disk q p) : Seg disk (z*q) (z*p) := by
  rw [Seg,← mul_add,mem_iff,mem_iff,norm_mul,norm_mul,hz,one_mul,one_mul]
  exact ⟨mem_iff.mp h.1,mem_iff.mp h.2⟩

def top : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def bottom : ℂ := ⟨-1/2,-Real.sqrt 3/2⟩

private theorem coordinate_bound (hp : Seg disk 1 p) : |p.im| ≤ Real.sqrt 3/2 := by
  have hh {x : ℂ} (hx : x ∈ disk) : x.re^2 + x.im^2 ≤ 1 := by
    rw [← norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_iff.mp hx) 2).trans_eq (one_pow 2)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt 3/2)).mp
  have h1 := hh hp.1
  have h2 := hh hp.2
  rw [add_re,one_re,add_im,one_im,add_zero] at h2
  rw [sq_abs]
  linarith only [h1,h2,sq_nonneg (p.re+1/2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem equality : Seg disk 1 top ∧ Seg disk 1 bottom := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> apply mem_iff.mpr <;> apply le_of_eq <;>
    apply norm_eq <;> simp only [top,bottom,add_re,add_im,one_im,one_re] <;> linarith

theorem F_eq (hz : ‖z‖ = 1) : F disk z = Real.sqrt 3 := by
  obtain ⟨h1,h2⟩ := equality
  have hh : z ∈ sym disk := by rw [sym_eq,mem_iff,hz]
  obtain ⟨p,q,hp,hq,he⟩ := body.exists_F hh
  have hn : ‖conj z‖ = 1 := by rw [norm_conj,hz]
  have hi : conj z * z = 1 := by rw [mul_comm,mul_conj,← Complex.sq_norm,hz]; simp
  apply le_antisymm
  · have h3 := seg_mul hn hp
    have h4 := seg_mul hn hq
    rw [hi] at h3 h4
    rw [← he,← det_mul hn z (p-q),hi,mul_sub]
    simp only [det,one_re,one_im,one_mul,zero_mul,sub_zero,sub_im]
    linarith only [(abs_le.mp (coordinate_bound h3)).2,(abs_le.mp (coordinate_bound h4)).1]
  · have hl := body.det_le_F (seg_mul hz h1) (seg_mul hz h2)
    rw [← mul_sub,det_mul hz,mul_one] at hl
    apply le_trans _ hl
    simp only [det,one_re,one_im,one_mul,zero_mul,sub_zero,sub_im,top,bottom]
    exact le_of_eq (by ring)

theorem delta_eq : delta disk = Real.sqrt 3 := by
  obtain ⟨z,hz,he⟩ := body.exists_delta
  exact he.symm.trans (F_eq (frontier_iff.mp hz))

theorem ratio_eq : detRatio disk = Real.sqrt 3 := by
  rw [detRatio,delta_eq,maxDet_eq,div_one]

theorem area_eq : area disk = Real.pi := by simp [area,Measure.real,disk]

theorem comparison_value : (3 + detRatio disk ^ 2) * maxDet disk / 2 = 3 := by
  rw [ratio_eq,maxDet_eq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

end
end Pessimal.Comparison.Disk
