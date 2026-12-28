module

public import Packing.GridReduce
import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/- If no period of the grid touches the central symmetral, at most one
point of each parity is on the body. Four supporting inequalities permit
a nonzero traceless symmetric deformation, with translation allowed. -/
namespace Pessimal.Grid
noncomputable section
open Set Filter Topology Metric
open scoped ComplexConjugate

variable {K : Set ℂ} {a b w : ℂ}

abbrev Parity := Bool × Bool

def parity (n : Index) : Parity := (decide (n.1 % 2 = 0),decide (n.2 % 2 = 0))

def Free (K : Set ℂ) (a b : ℂ) : Prop :=
  ∀ n : Index, n ≠ 0 → periodVec a b n ∉ sym K

private theorem Free.unique (hf : Free K a b) {m n : Index}
    (hn : w + periodVec a b n ∈ K) (hm : w + periodVec a b m ∈ K)
    (hp : parity n = parity m) : n = m := by
  have h1 : n.1 % 2 = 0 ↔ m.1 % 2 = 0 := by simpa [parity] using congrArg Prod.fst hp
  have h2 : n.2 % 2 = 0 ↔ m.2 % 2 = 0 := by simpa [parity] using congrArg Prod.snd hp
  let k : Index := ((n.1-m.1)/2,(n.2-m.2)/2)
  have he : n-m = k+k := by
    apply Prod.ext <;> simp only [k,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega
  by_contra hne
  have hk : k ≠ 0 := fun hh => hne (sub_eq_zero.mp (by rw [he,hh,add_zero]))
  apply hf k hk
  exact ⟨_,hn,_,hm,by rw [add_sub_add_left_eq_sub,← periodVec_sub,he,periodVec_add,two_mul]⟩

private theorem Free.reps (hf : Free K a b) (w : ℂ) :
    ∃ f : Parity → Index, ∀ n : Index, w + periodVec a b n ∈ K → f (parity n) = n := by
  classical
  let P := fun i n => w+periodVec a b n ∈ K ∧ parity n = i
  let f := fun i => if h : ∃ n, P i n then h.choose else (0 : Index)
  refine ⟨f,?_⟩
  intro n hn
  have hex : ∃ m, P (parity n) m := ⟨n,hn,rfl⟩
  have he : P (parity n) (f (parity n)) := by
    unfold f
    rw [dite_eq_left hex]
    exact hex.choose_spec
  exact hf.unique he.1 hn he.2

abbrev Normals := Parity → ℂ →L[ℝ] ℝ

def motions (p : Parity → ℂ) (f : Normals) : ℂ × ℂ →ₗ[ℝ] (Parity → ℝ) where
  toFun h i := f i (h.1 * conj (p i) + h.2)
  map_add' h k := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,add_mul,map_add,Pi.add_apply]
    rw [add_add_add_comm]
  map_smul' t h := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,← smul_add,map_smul,RingHom.id_apply,
      Pi.smul_apply]

private theorem parallel_normal (d x : ℂ) (f : ℂ →L[ℝ] ℝ) (hd : f d = 0) :
    f (-(d^2) * conj x) = ‖d‖^2 * f x := by
  have e : -(d^2)*conj x = ‖d‖^2 • x - (2*(d.re*x.re+d.im*x.im)) • d := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq d]
    apply Complex.ext <;> simp <;> ring
  rw [e,map_sub,map_smul,map_smul,hd,smul_zero,sub_zero,smul_eq_mul]

/-- Four one-sided inequalities on the four-dimensional space of traceless
symmetric deformations and translations. The deformation can be nonzero. -/
theorem four_normals (p : Parity → ℂ) (f : Normals) (c : ℂ) (hf : ∀ i, f i c < f i (p i)) :
    ∃ u d : ℂ, u ≠ 0 ∧ ∀ i, 0 ≤ f i (u * conj (p i) + d) := by
  by_cases hin : Function.Injective (motions p f)
  · have hr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (Parity → ℝ) := by
      simp [Module.finrank_prod,Complex.finrank_real_complex,Parity]
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hin
    obtain ⟨⟨u,d⟩,he⟩ := hs (fun i => |f i (conj (p i))|)
    have hw (i) : f i (u * conj (p i) + d) = |f i (conj (p i))| := congrFun he i
    by_cases hu : u = 0
    · subst u
      refine ⟨1,d,one_ne_zero,fun i => ?_⟩
      have hh := hw i
      rw [zero_mul,zero_add] at hh
      rw [one_mul,map_add,hh]
      linarith only [neg_le_abs (f i (conj (p i)))]
    · exact ⟨u,d,hu,fun i => (hw i).symm ▸ abs_nonneg _⟩
  obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hin
  obtain ⟨u,d,hud,hz⟩ : ∃ u d : ℂ, (u,d) ≠ (0:ℂ × ℂ) ∧ motions p f (u,d) = 0 :=
    ⟨(x-y).1,(x-y).2,sub_ne_zero.mpr hne,by rw [Prod.mk.eta,map_sub,he,sub_self]⟩
  have hw (i) : f i (u * conj (p i) + d) = 0 := congrFun hz i
  by_cases hu : u = 0
  · subst u
    have hd : d ≠ 0 := fun h => hud (by rw [h]; rfl)
    have hf0 (i) : f i d = 0 := by simpa using hw i
    refine ⟨-(d^2),-(-(d^2)*conj c),neg_ne_zero.mpr (pow_ne_zero _ hd),?_⟩
    intro i
    rw [← sub_eq_add_neg,map_sub,parallel_normal _ _ _ (hf0 i),parallel_normal _ _ _ (hf0 i)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hf i).le (sq_nonneg _))
  exact ⟨u,d,hu,fun i => (hw i).ge⟩

def vary (u d : ℂ) (t : ℝ) (x : ℂ) := x + t • (u * conj x + d)

theorem Free.outward (hf : Free K a b) (h : Good K a b w) (hK : Body K) :
    ∃ u d : ℂ, u ≠ 0 ∧ ∀ n : Index, w + periodVec a b n ∈ K →
      ∀ t : ℝ, 0 ≤ t → vary u d t (w + periodVec a b n) ∉ interior K := by
  obtain ⟨r,hr⟩ := hf.reps w
  let p := fun i => w + periodVec a b (r i)
  have sep (i : Parity) : ∃ g : ℂ →L[ℝ] ℝ, ∀ y ∈ interior K, g y < g (p i) :=
    geometric_hahn_banach_open_point hK.convex.interior isOpen_interior (h.cross (r i))
  choose f hsep using sep
  obtain ⟨c,hc⟩ := hK.interior_nonempty
  obtain ⟨u,d,hu,hd⟩ := four_normals p f c fun i => hsep i c hc
  refine ⟨u,d,hu,?_⟩
  intro n hn t ht
  have e : w + periodVec a b n = p (parity n) := by unfold p; rw [hr n hn]
  rw [e]
  intro hx
  have hg := hsep (parity n) _ hx
  rw [vary,map_add,map_smul,smul_eq_mul] at hg
  exact (not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg ht (hd _)))) hg

end
end Pessimal.Grid
