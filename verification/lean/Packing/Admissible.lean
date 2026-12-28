module

public import Packing.Construction

@[expose] public section

/- The converse to the half-length construction. A grid consists of the
centers of the point reflections, with periods half the translation periods.
It avoids the interior of K and its difference grid avoids int(S) off zero. -/
namespace Pessimal.Grid
noncomputable section
open Set Filter Topology Metric

variable {K : Set ℂ} {a b w z : ℂ}

structure Good (K : Set ℂ) (a b w : ℂ) : Prop where
  rank : det a b ≠ 0
  same : ∀ n : ℤ × ℤ, n ≠ 0 → periodVec a b n ∉ interior (sym K)
  cross : ∀ n : ℤ × ℤ, w + periodVec a b n ∉ interior K

theorem interior_ends (hK : Body K) (hz : z ∈ interior (sym K)) :
    ∃ p ∈ interior K, ∃ q ∈ interior K, p-q = 2*z := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 1, t • z ∈ interior (sym K) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage
      (show Continuous (fun t : ℝ => t • z) by fun_prop)).mem_nhds (by simpa using hz))
  obtain ⟨t,ht,hs⟩ := (eventually_mem_nhdsWithin.and he).exists
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  obtain ⟨p,hp,q,hq,hf⟩ := interior_subset hs
  obtain ⟨x,hx⟩ := hK.interior_nonempty
  have hc (u) (hu : u ∈ K) : (1-t⁻¹) • x + t⁻¹ • u ∈ interior K :=
    hK.convex.combo_interior_self_mem_interior hx hu
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1)) (inv_pos.mpr ht0).le (by ring)
  refine ⟨_,hc p hp,_,hc q hq,?_⟩
  rw [add_sub_add_left_eq_sub,← smul_sub,hf,← mul_smul_comm,inv_smul_smul₀ ht0.ne']

theorem half_period (a b : ℂ) (n : ℤ × ℤ) :
    2*periodVec (a/2) (b/2) n = periodVec a b n := by
  simp only [periodVec,Complex.real_smul]
  ring

theorem of_clear (hK : Body K) (hd : det a b ≠ 0) (hc : DoubleClear K a b w) :
    Good K (a/2) (b/2) (w/2) := by
  constructor
  · have hh : det (a/2) (b/2) = det a b / 4 := by simp [det]; ring
    rw [hh]
    exact div_ne_zero hd (by norm_num)
  · intro n hn hz
    obtain ⟨p,hp,q,hq,he⟩ := interior_ends hK hz
    rw [half_period] at he
    apply (disjoint_left.mp (hc (i := (false,0)) (j := (false,n))
      (fun h => hn (congrArg Prod.snd h).symm))) (a := p)
    · simpa [doubleCopy] using hp
    · change p ∈ interior (translate (periodVec a b n) K)
      rw [interior_translate]
      exact ⟨q,hq,by simp [← he]⟩
  · intro n hz
    set p := w/2 + periodVec (a/2) (b/2) n
    apply (disjoint_left.mp (hc (i := (false,0)) (j := (true,n)) (by simp))) (a := p)
    · simpa [doubleCopy] using hz
    · change p ∈ interior (translate (periodVec a b n) (turn w K))
      rw [interior_translate,interior_turn]
      refine ⟨w-p,⟨p,hz,rfl⟩,?_⟩
      unfold p
      rw [← half_period a b n]
      ring

theorem period_ne (hd : det a b ≠ 0) {n : ℤ × ℤ} (hn : n ≠ 0) : periodVec a b n ≠ 0 := by
  intro he
  have h := coords_periodVec hd n
  rw [he,map_zero] at h
  apply hn
  apply Prod.ext
  · simpa using congrArg Complex.re h.symm
  · simpa using congrArg Complex.im h.symm

theorem period_combine (a b : ℂ) (u v n : ℤ × ℤ) :
    periodVec (periodVec a b u) (periodVec a b v) n =
    periodVec a b (n.1*u.1+n.2*v.1,n.1*u.2+n.2*v.2) := by
  simp only [periodVec,Int.cast_add,Int.cast_mul,add_smul,mul_smul,smul_add]
  rw [add_add_add_comm]

theorem Good.change (h : Good K a b w) (u v m : ℤ × ℤ)
    (hr : det (periodVec a b u) (periodVec a b v) ≠ 0) :
    Good K (periodVec a b u) (periodVec a b v) (w+periodVec a b m) := by
  refine ⟨hr,?_,?_⟩
  · intro n hn
    have hne := period_ne hr hn
    rw [period_combine] at hne ⊢
    apply h.same
    intro he
    exact hne (by rw [he,periodVec_zero])
  · intro n
    rw [period_combine,add_assoc,← periodVec_add]
    exact h.cross _

end
end Pessimal.Grid
