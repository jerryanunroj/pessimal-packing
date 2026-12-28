module
public import Certificate.Turns

@[expose] public section

namespace Pessimal.Cert
noncomputable section

theorem scale_det (a b : ℂ) :
    det ((U:ℝ) • a) ((U:ℝ) • b) = (UU:ℝ) * det a b := by
  rw [smul_det,det_smul,uu_eq]
  ring

/-- The extremal height is attained inside the other closed half-planes. -/
def Tops (oct : Bool) (v : Params) (d : ℕ → ℝ) : Prop :=
  ∀ i < nverts oct, ∃ z : ℂ, det (z-v.point oct i) (v.edge oct i) = d i ∧
    ∀ j < nverts oct, j ≠ i → det (z-v.point oct j) (v.edge oct j) ≤ 0

theorem corner_height {x a b c : ℂ} (h1 : det x a ≤ 0) (h2 : det (x-b) c ≤ 0)
    (ab : 0 ≤ det a b) (bc : 0 ≤ det b c) :
    det x b * det a c ≤ det a b * det b c := by
  have e : det x b * det a c = det x a * det b c + det a b * det x c := by
    unfold det; ring
  rw [sub_det] at h2
  rw [e]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg h1 bc)).trans
    (mul_le_mul_of_nonneg_left (sub_nonpos.mp h2) ab)

namespace Marked
variable {K : Set ℂ} {v : Params} {oct : Bool} {d : ℕ → ℝ}

theorem cycle {i : ℕ} (hi : i < nverts oct) :
    let a := (i+(nverts oct-1))%nverts oct
    let b := (i+1)%nverts oct
    let c := (b+1)%nverts oct
    a < nverts oct ∧ b < nverts oct ∧ c < nverts oct ∧ a ≠ i ∧ b ≠ i ∧
    (a+1)%nverts oct = i ∧ c ≠ i ∧ c ≠ b := by
  cases oct <;> simp only [nverts,Bool.cond_true,Bool.cond_false] at hi ⊢ <;> omega

theorem turn (h : Marked K oct v) {i : ℕ} (hi : i < nverts oct) :
    0 < det (v.edge oct i) (v.edge oct ((i+1)%nverts oct)) := by
  obtain ⟨_,_,hc,_,_,_,e,e'⟩ := cycle hi
  have hor := h.oriented i hi _ hc e e'
  have hd := det_self (v.edge oct i)
  rw [Params.edge] at hd
  rw [Params.edge,det_sub] at hor
  rw [det_sub] at hd
  simp only [Params.edge,det_sub]
  linarith

theorem single (h : Marked K oct v) (ht : Tops oct v d) {i : ℕ} (hi : i < nverts oct) :
    let a := (i+(nverts oct-1))%nverts oct
    let c := (i+1)%nverts oct
    d i * det (v.edge oct a) (v.edge oct c) ≤
      det (v.edge oct a) (v.edge oct i) * det (v.edge oct i) (v.edge oct c) := by
  intro a c
  obtain ⟨ha,hc,_,nea,nec,ei,_,_⟩ := cycle hi
  obtain ⟨z,hz,hz'⟩ := ht i hi
  have ab := h.turn ha
  rw [ei] at ab
  rw [← hz]
  apply corner_height _ _ ab.le (h.turn hi).le
  · have e : v.point oct i = v.point oct a + v.edge oct a := by
      unfold Params.edge a
      rw [ei]
      abel
    rw [show z-v.point oct i=z-v.point oct a-v.edge oct a by rw [e]; abel,
      sub_det,det_self,sub_zero]
    exact hz' a ha nea
  · rw [show z-v.point oct i-v.edge oct i = z-v.point oct c by
      unfold Params.edge c; abel]
    exact hz' c hc nec

theorem roof (h : Marked K oct v) (ht : Tops oct v d) {i : ℕ} (hi : i < nverts oct) :
    (scaled v oct d).roof ((i+(nverts oct-1))%nverts oct) i ((i+1)%nverts oct) := by
  intro _
  obtain ⟨ha,_,_,_,_,ei,_,_⟩ := cycle hi
  have ab := h.turn ha
  rw [ei] at ab
  have bc := h.turn hi
  simp only [scaled,scale_det]
  rw [max_eq_right (mul_nonneg uu_pos.le ab.le),max_eq_right (mul_nonneg uu_pos.le bc.le)]
  linarith only [mul_le_mul_of_nonneg_left (h.single ht hi) (sq_nonneg (UU:ℝ))]

end Marked
end
end Pessimal.Cert
