module

public import Heptagon.Enlarge
public import Heptagon.Disks

@[expose] public section

/- The auxiliary fence forces all circumcenters into the square, even for
   facets on the boundary. The saturation then bounds the circumradii. -/
namespace Heptagon
noncomputable section

variable {n : ℕ} {P : Finset Pt} {ω : Pt → ℝ} {h : Heights}
variable {p q r C : Pt} {x y : ℝ}

theorem Framed.near_x (F : Framed n ω P) (hp : p ∈ P) (e : x ∈ ends n)
    (d : (p.x-x)^2 ≤ 1) : p.x = x ∧ p.y ∈ mesh n := by
  obtain ⟨a,ha,da⟩ := mesh_near (F.box p hp).2
  let u : Pt := ⟨x,a⟩
  have hu : u ∈ P := F.fence_in (fence_iff.mpr (Or.inl ⟨e,ha⟩))
  have eq : p = u := by
    by_contra hn
    have sep := F.pack.spacing2 hp hu hn
    dsimp only [u,d2] at sep
    have db := pow_le_pow_left₀ (abs_nonneg _) da 2
    rw [sq_abs] at db
    linarith
  rw [eq]
  exact ⟨rfl,ha⟩

theorem Framed.near_y (F : Framed n ω P) (hp : p ∈ P) (e : y ∈ ends n)
    (d : (p.y-y)^2 ≤ 1) : p.y = y ∧ p.x ∈ mesh n := by
  obtain ⟨a,ha,da⟩ := mesh_near (F.box p hp).1
  let u : Pt := ⟨a,y⟩
  have hu : u ∈ P := F.fence_in (fence_iff.mpr (Or.inr ⟨ha,e⟩))
  have eq : p = u := by
    by_contra hn
    have sep := F.pack.spacing2 hp hu hn
    dsimp only [u,d2] at sep
    have db := pow_le_pow_left₀ (abs_nonneg _) da 2
    rw [sq_abs] at db
    linarith
  rw [eq]
  exact ⟨rfl,ha⟩

theorem Framed.on_x (F : Framed n ω P) (hp : p ∈ P) (e : p.x ∈ ends n) : p.y ∈ mesh n :=
  (F.near_x hp e (by norm_num)).2

theorem Framed.on_y (F : Framed n ω P) (hp : p ∈ P) (e : p.y ∈ ends n) : p.x ∈ mesh n :=
  (F.near_y hp e (by norm_num)).2

private theorem exterior {z : ℝ} (h : (n:ℝ) < |z|) :
    ∃ x ∈ ends n, ∀ a : ℝ, |a| ≤ n → 0 ≤ (a-x)*(x-z) := by
  rcases lt_or_gt_of_ne (show z ≠ 0 by intro e; rw [e,abs_zero] at h; linarith) with k|k
  · rw [abs_of_neg k] at h
    exact ⟨-(n:ℝ),ends_iff.mpr (Or.inl rfl),fun a ha =>
      mul_nonneg (by linarith [(abs_le.mp ha).1]) (by linarith)⟩
  · rw [abs_of_pos k] at h
    exact ⟨(n:ℝ),ends_iff.mpr (Or.inr rfl),fun a ha =>
      mul_nonneg_of_nonpos_of_nonpos (by linarith [(abs_le.mp ha).2]) (by linarith)⟩

theorem EmptyDisk.center (D : EmptyDisk P C p q r) (e : Dart P h p q r)
    (F : Framed n ω P) : InSquare n C := by
  have ccw := e.ccw
  unfold turn at ccw
  constructor
  · by_contra! hx
    obtain ⟨a,ha,ea⟩ := exterior hx
    have touch {u : Pt} (hu : u ∈ P) (N : Nearest P C u) : u.x = a := by
      obtain ⟨bx,by'⟩ := F.box u hu
      obtain ⟨t,ht,et⟩ := mesh_approx by' C.y
      have dist := N ⟨a,t⟩ (F.fence_in (fence_iff.mpr (Or.inl ⟨ha,ht⟩)))
      dsimp only [d2] at dist
      exact (F.near_x hu ha (by linarith [ea _ bx])).1
    rw [touch e.first D.first,touch e.second D.second,touch e.third D.third] at ccw
    simp at ccw
  · by_contra! hy
    obtain ⟨a,ha,ea⟩ := exterior hy
    have touch {u : Pt} (hu : u ∈ P) (N : Nearest P C u) : u.y = a := by
      obtain ⟨bx,by'⟩ := F.box u hu
      obtain ⟨t,ht,et⟩ := mesh_approx bx C.x
      have dist := N ⟨t,a⟩ (F.fence_in (fence_iff.mpr (Or.inr ⟨ht,ha⟩)))
      dsimp only [d2] at dist
      exact (F.near_y hu ha (by linarith [ea _ by'])).1
    rw [touch e.first D.first,touch e.second D.second,touch e.third D.third] at ccw
    simp at ccw

theorem Framed.score (F : Framed n ω P) (g : Generic P h) (e : Dart P h p q r) :
    critical ≤ turn p q r/2 + credit ω p q r + credit ω q r p + credit ω r p q := by
  obtain ⟨C,D⟩ := e.disk g
  obtain ⟨z,hz,dist⟩ := F.cover C (D.center e F)
  exact D.score e F.pack ((D.first z hz).trans dist)

theorem Framed.next_y (F : Framed n ω P) (cp : Nearest P C p) (cq : Nearest P C q)
    (hp : p ∈ P) (hq : q ∈ P) (hC : InSquare n C)
    (hx : p.x ∈ ends n) (x : q.x = p.x) (y : p.y < q.y) : q.y-p.y = 2 := by
  obtain ⟨t,ht,dt⟩ := mesh_near hC.2
  have lo := mesh_gap (F.on_x hp hx) (F.on_x hq (x ▸ hx)) y
  have ht' := pow_le_pow_left₀ (abs_nonneg _) dt 2
  rw [sq_abs] at ht'
  have mem : Pt.mk p.x t ∈ P := F.fence_in (fence_iff.mpr (Or.inl ⟨hx,ht⟩))
  have a := cp _ mem
  have b := cq _ mem
  dsimp only [d2] at a b
  rw [x] at b
  nlinarith [sq_nonneg (2*C.y-p.y-q.y)]

theorem Framed.next_x (F : Framed n ω P) (cp : Nearest P C p) (cq : Nearest P C q)
    (hp : p ∈ P) (hq : q ∈ P) (hC : InSquare n C)
    (hy : p.y ∈ ends n) (y : q.y = p.y) (x : p.x < q.x) : q.x-p.x = 2 := by
  obtain ⟨t,ht,dt⟩ := mesh_near hC.1
  have lo := mesh_gap (F.on_y hp hy) (F.on_y hq (y ▸ hy)) x
  have ht' := pow_le_pow_left₀ (abs_nonneg _) dt 2
  rw [sq_abs] at ht'
  have mem : Pt.mk t p.y ∈ P := F.fence_in (fence_iff.mpr (Or.inr ⟨ht,hy⟩))
  have a := cp _ mem
  have b := cq _ mem
  dsimp only [d2] at a b
  rw [y] at b
  nlinarith [sq_nonneg (2*C.x-p.x-q.x)]

end
end Heptagon
