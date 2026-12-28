module

public import Packing.ShortPair

@[expose] public section

/- A repeated failure of tightness gives a positive density of distinct
charges. Each is paid either by a noncritical flag or by an added center. -/
namespace Pessimal.Seven
noncomputable section
open Heptagon Finset
open scoped Classical

variable {N : ℕ} {P T : Finset Pt} {h : Heights} {A : PlanePacking}
  {p q r : Pt} {ω : Pt → ℝ} {ε R : ℝ}

/-- The two finite inequalities used in the window estimate. -/
structure LocalBudget : Prop where
  score : ∀ {N ω P h p q r}, Framed N ω P → Generic P h → Dart P h p q r →
    0 ≤ gap ω p q r
  charges : ∀ {N ω P h}, Framed N ω P → Generic P h →
    ∑ z ∈ flags P h, charge ω z ≤ 4*((N:ℝ)+1)*(N+toll)

def expensive (P : Finset Pt) (h : Heights) (ω : Pt → ℝ) (ε : ℝ) : Finset Flag :=
  (flags P h).filter fun z => ε ≤ gap ω z.p z.q z.r

theorem deficit_sum (budget : LocalBudget) (F : Framed N ω P) (g : Generic P h) (ε : ℝ) :
    (flags P h).card * critical + (expensive P h ω ε).card * ε ≤
      3*(4*((N:ℝ)+1)*(N+toll)) := by
  have one (z : Flag) (hz : z ∈ flags P h) :
      critical + (if ε ≤ gap ω z.p z.q z.r then ε else 0) ≤
      charge ω z + charge ω z.rot + charge ω z.rot.rot := by
    have he : gap ω z.p z.q z.r =
        charge ω z + charge ω z.rot + charge ω z.rot.rot - critical := by
      rw [gap,shoelace]
      dsimp only [charge,Flag.rot]
      ring
    have hn : 0 ≤ gap ω z.p z.q z.r := budget.score F g (mem_flags.mp hz)
    split <;> linarith
  have hs := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_add_distrib,sum_add_distrib,rotate_sum P h (charge ω),
    rotate_sum P h (fun z => charge ω z.rot),rotate_sum P h (charge ω)] at hs
  unfold expensive
  linarith [budget.charges F g]

theorem bounded_deficit (budget : LocalBudget) (F : Framed N ω P) (g : Generic P h) (ε : ℝ)
    (ht : T ⊆ P) (hi : ∀ p ∈ T, InsideSquare N p)
    (hr : (N:ℝ) ≤ R+3) :
    6 * (T.card:ℝ) * critical + (expensive P h ω ε).card * ε ≤ 12*(R+4)^2 := by
  have hc : 6 * (T.card:ℝ) ≤ (flags P h).card := by exact_mod_cast F.count_flags g ht hi
  have hb : ((N:ℝ)+1)*((N:ℝ)+toll) ≤ (R+4)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by unfold toll; linarith)
      (by unfold toll; positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) N)])
  linarith [mul_le_mul_of_nonneg_right hc critical_pos.le,deficit_sum budget F g ε]

private theorem count_slots {ι : Type} {U : Finset ι} (x : ι → Pt)
    (sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 64 < d2 (x i) (x j))
    {E : Finset Pt} {G : Finset Flag}
    (hs : ∀ i ∈ U, (∃ p ∈ E, len (x i) p ≤ 4) ∨ ∃ z ∈ G, z.p = x i) :
    U.card ≤ E.card + G.card := by
  let anchor : Pt ⊕ Flag → Pt := Sum.elim id Flag.p
  have ex (i : U) : ∃ z : E.disjSum G, len (x i) (anchor z.val) ≤ 4 := by
    rcases hs i i.property with ⟨p,hp,hp'⟩|⟨f,hf,hf'⟩
    · exact ⟨⟨.inl p,inl_mem_disjSum.mpr hp⟩,hp'⟩
    · exact ⟨⟨.inr f,inr_mem_disjSum.mpr hf⟩,by
        change len (x _) f.p ≤ 4
        simp [hf',len]⟩
  choose f hf using ex
  have hd (i : U) : d2 (x i) (anchor (f i).val) ≤ 16 := by
    rw [← len_sq]
    exact (pow_le_pow_left₀ (len_nonneg _ _) (hf i) 2).trans (by norm_num)
  rw [← card_disjSum]
  apply card_le_card_of_injective (f := f)
  intro i j he
  apply Subtype.ext
  by_contra hn
  have h' := hd i
  rw [he] at h'
  linarith [sep i i.property j j.property hn,hd j,
    d2_triangle (x i) (x j) (anchor (f j).val)]


theorem mem_centers_origin : p ∈ A.centersIn origin R ↔
    p ∈ A.centers ∧ InSquare R p := by
  rw [A.mem_centersIn,inSquare_iff,inSquare_origin_iff]
  rfl

theorem neighbor_square (hp : InSquare (R-4) p) (hq : len p q ≤ 4) :
    InSquare R q := by
  rw [inSquare_origin_iff] at hp ⊢
  have h := square_chain (square_of_len hq) hp
  rwa [add_sub_cancel] at h

private theorem charge_site (budget : LocalBudget) (F : Framed N A.mark P) (g : Generic P h)
    (inc : A.centersIn origin R ⊆ P) (hp : p ∈ A.centers)
    (ip : InsideSquare N p) (bp : InSquare (R-4) p) (bad : ¬ Star A p)
    (he : ∀ q r, q ∈ A.centers → r ∈ A.centers →
      len p q ≤ 4 → len r p ≤ 4 → 0 < gap A.mark p q r → ε ≤ gap A.mark p q r) :
    (∃ q ∈ P.filter (fun z => InSquare R z) \ A.centersIn origin R, len p q ≤ 4) ∨
      ∃ z ∈ expensive P h A.mark ε, z.p = p := by
  have neighbors (q : Pt) (hq : q ∈ A.centers) (hl : len p q ≤ 4) : q ∈ P :=
    inc (mem_centers_origin.mpr ⟨hq,neighbor_square bp hl⟩)
  have hp' := neighbors p hp (by simp [len])
  by_contra hn
  apply bad
  apply star_of_tight F g hp' ip (fun q hq hd => neighbors q hq (by linarith))
  intro q r e
  obtain ⟨hpq,hqr,hrp,hrad⟩ := dart_bounds F g e
  have keep {q : Pt} (hq : q ∈ P) (hl : len p q ≤ 4) : q ∈ A.centers := by
    by_contra hq'
    apply hn
    exact .inl ⟨q,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hq,neighbor_square bp hl⟩,
      fun hz => hq' (mem_centers_origin.mp hz).1⟩,hl⟩
  have hq := keep e.second hpq
  have hr := keep e.third (by rw [len_symm]; exact hrp)
  refine ⟨hp,hq,hr,e.ccw,hpq,hqr,hrp,hrad,?_⟩
  have hge : 0 ≤ gap A.mark p q r := budget.score F g e
  by_contra hne
  exact hn (.inr ⟨⟨p,q,r⟩,mem_filter.mpr ⟨mem_flags.mpr e,
    he q r hq hr hpq hrp (lt_of_le_of_ne hge (Ne.symm hne))⟩,rfl⟩)

theorem separated_deficit (budget : LocalBudget) {ι : Type} {U : Finset ι}
    (hε : 0 < ε) (hε' : ε ≤ 6*critical) (hr : 0 ≤ R)
    (x : ι → Pt)
    (sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 64 < d2 (x i) (x j))
    (inner : ∀ i ∈ U, InSquare (R-4) (x i))
    (act : ∀ i ∈ U, x i ∈ A.centers)
    (bad : ∀ i ∈ U, ¬Star A (x i))
    (he : ∀ i ∈ U, ∀ q r, q ∈ A.centers → r ∈ A.centers →
      len (x i) q ≤ 4 → len r (x i) ≤ 4 →
      0 < gap A.mark (x i) q r → ε ≤ gap A.mark (x i) q r) :
    6 * (A.centersIn origin R).card * critical + U.card * ε ≤ 12*(R+4)^2 := by
  let B := A.centersIn origin R
  let N := ⌈R⌉₊ + 2
  have hi : R+2 ≤ N := by unfold N; push_cast; linarith [Nat.le_ceil R]
  have lo : (N:ℝ) ≤ R+3 := by unfold N; push_cast; linarith [Nat.ceil_lt_add_one hr]
  obtain ⟨Q,sub,F⟩ := enlarge
    (A.packed (S := B) (fun _ hp => (mem_centers_origin.mp hp).1))
    (fun _ hp => (mem_centers_origin.mp hp).2) hi
  obtain ⟨h,g⟩ := generic_exists Q
  let T := Q.filter (fun z => InSquare R z)
  have ht : B ⊆ T := fun p hp => mem_filter.mpr ⟨sub hp,(mem_centers_origin.mp hp).2⟩
  have hs : T ⊆ Q := filter_subset _ _
  have hit (p : Pt) (hp : p ∈ T) : InsideSquare N p :=
    ⟨by linarith [(mem_filter.mp hp).2.1],by linarith [(mem_filter.mp hp).2.2]⟩
  have hip (i : ι) (hi' : i ∈ U) : InsideSquare N (x i) :=
    ⟨by linarith [(inner i hi').1],by linarith [(inner i hi').2]⟩
  have hcount : (U.card : ℝ) ≤ ((T \ B).card : ℝ) + (expensive Q h A.mark ε).card := by
    exact_mod_cast count_slots x sep (fun i hi' =>
      charge_site budget F g sub (act _ hi') (hip _ hi') (inner _ hi') (bad _ hi') (he _ hi'))
  have htotal : ((T \ B).card : ℝ) + B.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ht
  have hc := bounded_deficit budget F g ε hs hit lo
  change 6 * (B.card:ℝ) * critical + U.card * ε ≤ _
  linarith only [hc,mul_le_mul_of_nonneg_right hcount hε.le,
    mul_le_mul_of_nonneg_left hε' (Nat.cast_nonneg (T \ B).card),
    congrArg (fun s => 6*s*critical) htotal]

end
end Pessimal.Seven

