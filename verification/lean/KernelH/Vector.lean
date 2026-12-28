module

public import KernelH.Slopes
public import Heptagon.Turns

@[expose] public section

/- Two-dimensional vector identities. Product coordinates also provide
   the topology needed in the minimization argument. -/
namespace Heptagon.ShortEdge
noncomputable section
open Real

abbrev Vec := ℝ × ℝ

def vec (p q : Pt) : Vec := (q.x-p.x,q.y-p.y)
def dot (a b : Vec) := a.1*b.1+a.2*b.2
def cross (a b : Vec) := a.1*b.2-a.2*b.1
def perp (a : Vec) : Vec := (-a.2,a.1)
def dir (x : ℝ) : Vec := (cos x,sin x)

section Algebra
variable (a b c : Vec) (x : ℝ)

theorem dot_symm : dot a b = dot b a := by unfold dot; ring
theorem cross_rev : cross a b = -cross b a := by unfold cross; ring
@[simp] theorem cross_self : cross a a = 0 := by unfold cross; ring
@[simp] theorem dot_zero : dot a 0 = 0 := by simp [dot]
@[simp] theorem zero_dot : dot 0 a = 0 := by simp [dot]
@[simp] theorem cross_zero : cross a 0 = 0 := by simp [cross]
@[simp] theorem zero_cross : cross 0 a = 0 := by simp [cross]

@[simp] theorem add_dot : dot (a+b) c = dot a c+dot b c := by simp [dot]; ring
@[simp] theorem dot_add : dot a (b+c) = dot a b+dot a c := by simp [dot]; ring
@[simp] theorem sub_dot : dot (a-b) c = dot a c-dot b c := by simp [dot]; ring
@[simp] theorem dot_sub : dot a (b-c) = dot a b-dot a c := by simp [dot]; ring
@[simp] theorem neg_dot : dot (-a) b = -dot a b := by simp [dot]; ring
@[simp] theorem dot_neg : dot a (-b) = -dot a b := by simp [dot]; ring
@[simp] theorem smul_dot : dot (x • a) b = x*dot a b := by simp [dot]; ring
@[simp] theorem dot_smul : dot a (x • b) = x*dot a b := by simp [dot]; ring
@[simp] theorem add_cross : cross (a+b) c = cross a c+cross b c := by simp [cross]; ring
@[simp] theorem cross_add : cross a (b+c) = cross a b+cross a c := by simp [cross]; ring
@[simp] theorem sub_cross : cross (a-b) c = cross a c-cross b c := by simp [cross]; ring
@[simp] theorem cross_sub : cross a (b-c) = cross a b-cross a c := by simp [cross]; ring
@[simp] theorem neg_cross : cross (-a) b = -cross a b := by simp [cross]; ring
@[simp] theorem cross_neg : cross a (-b) = -cross a b := by simp [cross]; ring
@[simp] theorem smul_cross : cross (x • a) b = x*cross a b := by simp [cross]; ring
@[simp] theorem cross_smul : cross a (x • b) = x*cross a b := by simp [cross]; ring
@[simp] theorem perp_dot : dot (perp a) b = cross a b := by simp [dot,perp,cross]; ring
@[simp] theorem dot_perp : dot a (perp b) = -cross a b := by simp [dot,perp,cross]; ring
@[simp] theorem perp_cross : cross (perp a) b = -dot a b := by simp [dot,perp,cross]; ring
@[simp] theorem cross_perp : cross a (perp b) = dot a b := by simp [dot,perp,cross]
@[simp] theorem perp_perp : perp (perp a) = -a := by ext <;> simp [perp]

theorem square_nonneg : 0 ≤ dot a a := by unfold dot; nlinarith [sq_nonneg a.1,sq_nonneg a.2]
theorem square_eq : dot a a = a.1^2+a.2^2 := by unfold dot; ring
theorem square_expand : dot a b^2+cross a b^2 = dot a a*dot b b := by unfold dot cross; ring
theorem dot_cs : dot a b^2 ≤ dot a a*dot b b := by linarith [square_expand a b,sq_nonneg (cross a b)]
theorem cross_cs : cross a b^2 ≤ dot a a*dot b b := by linarith [square_expand a b,sq_nonneg (dot a b)]

theorem resolve (ha : dot a a = 1) : b = dot a b • a + cross a b • perp a := by
  ext <;> simp [dot,cross,perp] <;> unfold dot at ha
  · linarith only [congrArg (fun z => z*b.1) ha]
  · linarith only [congrArg (fun z => z*b.2) ha]

theorem dot_resolve (ha : dot a a = 1) :
    dot b c = dot a b * dot a c + cross a b * cross a c := by
  unfold dot cross at *
  linarith only [congrArg (fun z => z*(b.1*c.1+b.2*c.2)) ha]

theorem cross_resolve (ha : dot a a = 1) :
    cross b c = dot a b * cross a c - cross a b * dot a c := by
  unfold dot cross at *
  linarith only [congrArg (fun z => z*(b.1*c.2-b.2*c.1)) ha]

theorem two_lines (h : cross a b ≠ 0) (u v : ℝ) : ∃ p, dot a p = u ∧ dot b p = v := by
  refine ⟨(v/cross a b) • perp a - (u/cross a b) • perp b,?_,?_⟩
  · simp [h]
  · simp [cross_rev b a,h]

@[simp] theorem dir_unit : dot (dir x) (dir x) = 1 := by
  simpa [dir,dot,sq] using Real.cos_sq_add_sin_sq x

theorem dot_dir (y : ℝ) : dot (dir x) (dir y) = cos (y-x) := by
  simp [dot,dir,cos_sub]; ring

theorem cross_dir (y : ℝ) : cross (dir x) (dir y) = sin (y-x) := by
  simp [cross,dir,sin_sub]; ring

theorem neg_dir : dir (x+π) = -dir x := by simp [dir]

theorem dir_add (y : ℝ) : dir (x+y) = cos y • dir x + sin y • perp (dir x) := by
  ext <;> simp [dir,perp,cos_add,sin_add] <;> ring

theorem vec_closed (p q r : Pt) : vec p q + vec q r + vec r p = 0 := by
  ext <;> simp [vec]

theorem vec_rev (p q : Pt) : vec q p = -vec p q := by ext <;> simp [vec]
theorem vec_len (p q : Pt) : dot (vec p q) (vec p q) = len p q^2 := by
  rw [len_sq,square_eq]
  rfl

theorem vec_turn (p q r : Pt) : cross (vec p q) (vec q r) = turn p q r := by
  unfold cross vec turn
  dsimp
  ring

theorem vec_arg {p q : Pt} (h : p ≠ q) : vec p q = len p q • dir (arg p q) := by
  ext <;> simp [vec,dir,(arg_eq h).1,(arg_eq h).2]

theorem cyclic (h : a+b+c=0) : b+c+a=0 := by rw [← h]; abel
theorem cyclic_cross (h : a+b+c=0) : cross b c = cross a b := by
  have hh := congrArg (cross b) h
  simp only [cross_add,cross_self,cross_zero] at hh
  linarith [cross_rev a b]

end Algebra

/-- The two normals at the corner opposite to the specified edge. -/
structure Joint (a : Pose) (b c : Vec) : Prop where
  positive : 0 < a.x
  upper : a.x < 7
  sine : cross b c = sin (t*a.x)
  cosine : dot b c = -cos (t*a.x)

theorem Joint.pos {a : Pose} {b c : Vec} (h : Joint a b c) : 0 < cross b c :=
  h.sine.trans_gt (sin_angle h.positive h.upper)

end
end Heptagon.ShortEdge
