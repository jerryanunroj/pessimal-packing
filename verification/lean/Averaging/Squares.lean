module

public import Averaging.Saturation

@[expose] public section

/- Periodize an arbitrary patch selected by marks in a half-open square.
The gap g between square repeats can equal twice the circumradius. -/
namespace Pessimal.Averaging
noncomputable section
open Set Metric MeasureTheory Filter Topology

variable {K : Set ℂ} {S : Set (Set ℂ)} {p : Set ℂ → ℂ} {r s g ρ : ℝ} {u x y : ℂ}

structure Marks (S : Set (Set ℂ)) (p : Set ℂ → ℂ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  mem : ∀ A ∈ S, p A ∈ A
  bound : ∀ A ∈ S, A ⊆ closedBall (p A) r

theorem marks_of_disk (hs : Family K S) (hu : u ∈ K)
    (hk : K ⊆ closedBall u r) : ∃ p, Marks S p r := by
  classical
  have hm (A : Set ℂ) : ∃ y, A ∈ S → y ∈ A ∧ A ⊆ closedBall y r := by
    by_cases ha : A ∈ S
    · obtain ⟨e,rfl⟩ := hs.1 _ ha
      exact ⟨e u, fun _ => ⟨mem_image_of_mem _ hu, by rw [← e.image_closedBall]; exact image_mono hk⟩⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose p hp using hm
  exact ⟨p,dist_nonneg.trans (mem_closedBall.mp (hk hu)),
    fun A ha => (hp A ha).1, fun A ha => (hp A ha).2⟩

theorem marks_exists (hK : Body K) (hs : Family K S) : ∃ p r, Marks S p r := by
  obtain ⟨u,hu⟩ := hK.interior_nonempty
  obtain ⟨r,hr⟩ := hK.compact.isBounded.subset_closedBall u
  obtain ⟨p,hp⟩ := marks_of_disk hs (interior_subset hu) hr
  exact ⟨p,r,hp⟩

def right (s : ℝ) : ℂ := ⟨s,0⟩
def up (s : ℝ) : ℂ := ⟨0,s⟩
def tile (s : ℝ) (u : ℂ) : Set ℂ := translate u (cell (right s) (up s))
def shift (s : ℝ) (n : ℤ × ℤ) : ℂ := periodVec (right s) (up s) n

theorem tile_det (s : ℝ) : det (right s) (up s) = s^2 := by simp [det,right,up,pow_two]

theorem tile_ne (hs : 0 < s) : det (right s) (up s) ≠ 0 := by
  rw [tile_det]
  exact (pow_pos hs _).ne'

theorem tile_bounded (s : ℝ) (u : ℂ) : Bornology.IsBounded (tile s u) := by
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp (cell_bounded (right s) (up s))
  apply Metric.isBounded_iff.mpr
  refine ⟨D,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (dist_add_left _ _ _).trans_le (hD hx hy)

theorem base_mem (s : ℝ) (u : ℂ) : u ∈ tile s u :=
  ⟨0,⟨0,⟨le_rfl,zero_lt_one⟩,0,⟨le_rfl,zero_lt_one⟩,by simp⟩,add_zero _⟩

theorem tile_bounds (hs : 0 < s) (hx : x ∈ tile s u) :
    x.re ∈ Ico u.re (u.re+s) ∧ x.im ∈ Ico u.im (u.im+s) := by
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩ := hx
  have he {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) (t : ℝ) : t + z*s ∈ Ico t (t+s) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hz.1 hs.le),
      add_lt_add_right (mul_lt_of_lt_one_left hs hz.2) _⟩
  simpa [right,up] using And.intro (he ha u.re) (he hb u.im)

theorem tile_diam (hs : 0 < s) (hx : x ∈ tile s u) (hy : y ∈ tile s u) :
    dist x y ≤ √2 * s := by
  have h (t a b : ℝ) (ha : a ∈ Ico t (t+s)) (hb : b ∈ Ico t (t+s)) :
      (a-b)^2 ≤ s^2 := by
    rw [sq_le_sq,abs_of_pos hs,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  obtain ⟨hx,hx'⟩ := tile_bounds hs hx
  obtain ⟨hy,hy'⟩ := tile_bounds hs hy
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.le),
    mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),dist_eq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [h _ _ _ hx hy,h _ _ _ hx' hy']

private theorem level_distance {x y t : ℝ} {n m : ℤ} (hs : 0 < s) (hg : 0 ≤ g)
    (hx : x ∈ Ico t (t+s)) (hy : y ∈ Ico t (t+s)) (hne : n ≠ m) :
    g < |(n:ℝ) * (s+g) + x - ((m:ℝ) * (s+g) + y)| := by
  have he {a b : ℤ} (h : a < b) : (a:ℝ) * (s+g) + (s+g) ≤ (b:ℝ) * (s+g) := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a+1 ≤ b by omega))
      (add_nonneg hs.le hg)
  rcases lt_or_gt_of_ne hne with h | h
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith only [he h,hx.2,hy.1]
  · apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [he h,hy.2,hx.1]

/-- In particular a gap of four separates the centers in different
repeats by more than four. -/
theorem apart {n m : ℤ × ℤ} (hs : 0 < s) (hg : 0 ≤ g)
    (hx : x ∈ tile s u) (hy : y ∈ tile s u) (hne : n ≠ m) :
    g < dist (shift (s+g) n + x) (shift (s+g) m + y) := by
  rw [dist_eq_norm]
  by_cases h₁ : n.1 ≠ m.1
  · apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    simpa [shift,periodVec,right,up] using
      level_distance hs hg (tile_bounds hs hx).1 (tile_bounds hs hy).1 h₁
  · have h₂ : n.2 ≠ m.2 := fun he => hne (Prod.ext (not_not.mp h₁) he)
    apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
    simpa [shift,periodVec,right,up] using
      level_distance hs hg (tile_bounds hs hx).2 (tile_bounds hs hy).2 h₂

def inside (S : Set (Set ℂ)) (p : Set ℂ → ℂ) (s : ℝ) (u : ℂ) :=
  {A ∈ S | p A ∈ tile s u}

theorem inside_finite (hK : Body K) (hs : Family K S) (hp : Marks S p r) (s : ℝ) (u : ℂ) :
    (inside S p s u).Finite :=
  (finite_meeting hK hs (tile_bounded s u)).subset (fun A ha => ⟨ha.1,p A,hp.mem A ha.1,ha.2⟩)

theorem inside_compact (hK : Body K) (hs : Family K S) (hp : Marks S p r) (s : ℝ) (u : ℂ) :
    IsCompact (⋃₀ inside S p s u) :=
  (inside_finite hK hs hp s u).isCompact_sUnion fun _ ha => (member_body hK hs ha.1).compact

theorem inside_separated (hp : Marks S p r) (hs : 0 < s) (hg : 2*r ≤ g) (u : ℂ) :
    Separated (right (s+g)) (up (s+g)) (⋃₀ inside S p s u) := by
  intro n m hne
  apply disjoint_left.mpr
  rintro _ ⟨x,⟨A,hA,hx⟩,rfl⟩ ⟨y,⟨B,hB,hy⟩,he⟩
  have hl := apart hs ((mul_nonneg two_pos.le hp.nonneg).trans hg) hA.2 hB.2 hne
  change shift (s+g) m + y = shift (s+g) n + x at he
  have hu := dist_triangle (shift (s+g) n + p A) (shift (s+g) n + x) (shift (s+g) m + p B)
  rw [dist_add_left,← he,dist_add_left,dist_comm (p A)] at hu
  linarith only [hu,hl,hg,mem_closedBall.mp (hp.bound A hA.1 hx),
    mem_closedBall.mp (hp.bound B hB.1 hy)]

/-- A candidate upper bound on the densities of periodic packings. -/
def PeriodicBound (K : Set ℂ) (ρ : ℝ) : Prop :=
  ∀ S, Family K S → DoublyPeriodic S → densityOf S (fun _ => 0) ≤ ρ

theorem square_area_bound (hK : Body K) (hf : Family K S) (hp : Marks S p r)
    (hb : PeriodicBound K ρ) (hs : 0 < s) (hg : 2*r ≤ g) (u : ℂ) :
    area (⋃₀ inside S p s u) ≤ ρ * (s+g)^2 := by
  have hw := add_pos_of_pos_of_nonneg hs ((mul_nonneg two_pos.le hp.nonneg).trans hg)
  have hd := inside_separated hp hs hg u
  have hc := inside_compact hK hf hp s u
  have hi : Family K (inside S p s u) :=
    ⟨fun _ ha => hf.1 _ ha.1,fun _ ha _ hb hn => hf.2 ha.1 hb.1 hn⟩
  have hm := hb _ (repeats_family hi hd) (repeats_periods (tile_ne hw) _).periodic
  have ht := (repeats_limit (tile_ne hw) hd hc.measurableSet hc.isBounded (fun _ => 0)).limsup_eq
  rw [densityOf,ht,tile_det,abs_of_nonneg (sq_nonneg _),div_le_iff₀ (pow_pos hw 2)] at hm
  exact hm

theorem square_count (hK : Body K) (hf : Family K S) (hp : Marks S p r)
    (hb : PeriodicBound K ρ) (hs : 0 < s) (hg : 2*r ≤ g) (u : ℂ) :
    (inside S p s u).ncard * area K ≤ ρ * (s+g)^2 := by
  rw [← finite_area hK hf (inside_finite hK hf hp s u) (fun _ ha => ha.1)]
  exact square_area_bound hK hf hp hb hs hg u

end
end Pessimal.Averaging
