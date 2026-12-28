module
public import Certificate.Ratios
public import Certificate.Rows
public import Universal.Frame

@[expose] public section

namespace Pessimal.Cert
noncomputable section

theorem det_swap (x y : ℂ) : det x y = -det y x := by unfold det; ring
@[simp] theorem det_self (x : ℂ) : det x x = 0 := by unfold det; ring
@[simp] theorem det_zero (x : ℂ) : det x 0 = 0 := by simp [det]
@[simp] theorem zero_det (x : ℂ) : det 0 x = 0 := by simp [det]
theorem det_add (x y z : ℂ) : det x (y+z) = det x y + det x z := by
  simp only [det,Complex.add_re,Complex.add_im]; ring
theorem add_det (x y z : ℂ) : det (x+y) z = det x z + det y z := by
  simp only [det,Complex.add_re,Complex.add_im]; ring
theorem det_sub (x y z : ℂ) : det x (y-z) = det x y - det x z := by
  simp only [det,Complex.sub_re,Complex.sub_im]; ring
theorem sub_det (x y z : ℂ) : det (x-y) z = det x z - det y z := by
  simp only [det,Complex.sub_re,Complex.sub_im]; ring
theorem det_smul (x : ℂ) (t : ℝ) (y : ℂ) : det x (t • y) = t * det x y := by
  simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
theorem smul_det (t : ℝ) (x y : ℂ) : det (t • x) y = t * det x y := by
  simp only [det,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
theorem det_neg (x y : ℂ) : det x (-y) = -det x y := by
  simp only [det,Complex.neg_re,Complex.neg_im]; ring
theorem neg_det (x y : ℂ) : det (-x) y = -det x y := by
  simp only [det,Complex.neg_re,Complex.neg_im]; ring

theorem decompose {a b : ℂ} (hab : det a b ≠ 0) (z : ℂ) :
    z = (det z b / det a b) • a + (det a z / det a b) • b := by
  have h := (frame a b hab).apply_symm_apply z
  rw [frame_apply,frame_symm_re,frame_symm_im] at h
  exact h.symm

variable {z : Dev}

theorem ratios_ok {a b c : Form} {x y d : ℝ} (hz : Cube z)
    (ha : a.Has z x) (hb : b.Has z y) (hc : c.Has z d) (h : (ratios a b c).ok = true) :
    0 < d ∧ 0 ≤ x/d ∧ 0 ≤ y/d ∧
    (ratio a c).Holds (P * (x/d)) ∧ (ratio b c).Holds (P * (y/d)) := by
  simp only [ratios,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hn⟩,hm⟩ := h
  have hd' : 0 < d := lt_of_lt_of_le (by exact_mod_cast hd) (hc.lower hz)
  have hn' : 0 ≤ x := le_trans (by exact_mod_cast hn) (ha.lower hz)
  have hm' : 0 ≤ y := le_trans (by exact_mod_cast hm) (hb.lower hz)
  exact ⟨hd', div_nonneg hn' hd'.le, div_nonneg hm' hd'.le,
    rounded_ratio hz ha hc hn hd, rounded_ratio hz hb hc hm hd⟩

theorem cone_ok {X A B : Vec} {x a b : ℂ} (hz : Cube z)
    (hx : X.Has z x) (ha : A.Has z a) (hb : B.Has z b)
    (h : (cone X A B).ok = true) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • a + β • b ∧
      (cone X A B).left.Holds (P*α) ∧ (cone X A B).right.Holds (P*β) := by
  dsimp only [cone] at h ⊢
  split at h <;> rename_i hd
  · rw [ite_eq_left hd]
    obtain ⟨hp,hn,hm,hl,hr⟩ := ratios_ok hz (Form.of_cross hx hb hz)
      (Form.of_cross ha hx hz) (Form.of_cross ha hb hz) h
    exact ⟨_,_,hn,hm,decompose hp.ne' x,hl,hr⟩
  · rw [ite_eq_right hd]
    obtain ⟨hp,hn,hm,hl,hr⟩ := ratios_ok hz (Form.of_cross hb hx hz)
      (Form.of_cross hx ha hz) (Form.of_cross hb ha hz) h
    exact ⟨_,_,hn,hm,(decompose hp.ne' x).trans (add_comm _ _),hl,hr⟩

end
end Pessimal.Cert
