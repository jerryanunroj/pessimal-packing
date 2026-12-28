module

public import Packing.Cubic

@[expose] public section

/- Exact algebra of second-order expansions. The coefficient matrix in
the quadratic remainder is continuous, so strict sign tests at zero
hold throughout a neighborhood. -/
namespace Pessimal.Near.Basis7
noncomputable section

abbrev Idx := Fin 8
abbrev V := Idx → ℝ
abbrev Mat := Idx → Idx → ℝ

def first (a x : V) : ℝ := ∑ i, x i * a i
def second (q : Mat) (x : V) : ℝ := ∑ i, ∑ j, x i * x j * q i j

theorem first_continuous (a : V) : Continuous (first a) := by unfold first; fun_prop

theorem first_add (a b x : V) :
    first (fun i => a i+b i) x = first a x + first b x := by
  simp only [first,mul_add,Finset.sum_add_distrib]

theorem second_add (a b : Mat) (x : V) :
    second (fun i j => a i j+b i j) x = second a x + second b x := by
  simp only [second,mul_add,Finset.sum_add_distrib]

theorem first_sub (a b x : V) :
    first (fun i => a i-b i) x = first a x - first b x := by
  simp only [first,mul_sub,Finset.sum_sub_distrib]

theorem second_sub (a b : Mat) (x : V) :
    second (fun i j => a i j-b i j) x = second a x - second b x := by
  simp only [second,mul_sub,Finset.sum_sub_distrib]

theorem first_scale (t : ℝ) (a x : V) :
    first (fun i => t*a i) x = t*first a x := by
  simp only [first,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem second_scale (t : ℝ) (a : Mat) (x : V) :
    second (fun i j => t*a i j) x = t*second a x := by
  simp only [second,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem first_outer (a b x : V) :
    second (fun i j => a i*b j) x = first a x * first b x := by
  rw [second,first,first,Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

structure Jet where
  val : Cub
  grad : Idx → Cub
  mat : Idx → Idx → Cub

namespace Jet

def atom (k : Cub) : Jet := ⟨k,fun _ => 0,fun _ _ => 0⟩

def variableAt (j : Idx) : Jet := ⟨0,fun i => if i = j then 1 else 0,fun _ _ => 0⟩

def plus (a b : Jet) : Jet :=
  ⟨a.val+b.val,fun i => a.grad i+b.grad i,fun i j => a.mat i j+b.mat i j⟩

def minus (a b : Jet) : Jet :=
  ⟨a.val-b.val,fun i => a.grad i-b.grad i,fun i j => a.mat i j-b.mat i j⟩

def times (a b : Jet) : Jet :=
  ⟨a.val*b.val,fun i => b.val*a.grad i+a.val*b.grad i,
    fun i j => b.val*a.mat i j+a.val*b.mat i j+a.grad i*b.grad j⟩

def linear (a : Jet) : V := fun i => (a.grad i).val

def Tracks (a : Jet) (f : V → ℝ) : Prop :=
  Continuous f ∧ ∃ q : V → Mat, (∀ i j, Continuous (fun x => q x i j)) ∧
    (∀ i j, q 0 i j = (a.mat i j).val) ∧
    ∀ x, f x = a.val.val + first a.linear x + second (q x) x

theorem Tracks.origin {a : Jet} {f : V → ℝ} (h : a.Tracks f) : f 0 = a.val.val := by
  obtain ⟨_,q,_,_,he⟩ := h
  simpa [first,second] using he 0

theorem atom_ok (k : Cub) : (atom k).Tracks (fun _ => k.val) := by
  refine ⟨continuous_const,fun _ _ _ => 0,fun _ _ => continuous_const,?_,?_⟩
  · simp [atom]
  · simp [atom,linear,first,second]

theorem variable_ok (j : Idx) : (variableAt j).Tracks (fun x => x j) := by
  refine ⟨continuous_apply _,fun _ _ _ => 0,fun _ _ => continuous_const,?_,?_⟩
  · simp [variableAt]
  · simp [variableAt,linear,first,second,apply_ite]

variable {a b : Jet} {f g : V → ℝ}

theorem Tracks.plus_ok (ha : a.Tracks f) (hb : b.Tracks g) :
    (a.plus b).Tracks (fun x => f x + g x) := by
  obtain ⟨hf,A,hA,hA0,he⟩ := ha
  obtain ⟨hg,B,hB,hB0,he'⟩ := hb
  refine ⟨hf.add hg,fun x i j => A x i j+B x i j,
    fun i j => (hA i j).add (hB i j),?_,?_⟩
  · simp [hA0,hB0,plus]
  · intro x
    have hh : (a.plus b).linear = fun i => a.linear i + b.linear i := by
      funext i; simp [linear,plus]
    dsimp only
    rw [hh,first_add,second_add,he,he']
    simp only [plus,Cub.val_add]
    ring

theorem Tracks.minus_ok (ha : a.Tracks f) (hb : b.Tracks g) :
    (a.minus b).Tracks (fun x => f x - g x) := by
  obtain ⟨hf,A,hA,hA0,he⟩ := ha
  obtain ⟨hg,B,hB,hB0,he'⟩ := hb
  refine ⟨hf.sub hg,fun x i j => A x i j-B x i j,
    fun i j => (hA i j).sub (hB i j),?_,?_⟩
  · simp [hA0,hB0,minus]
  · intro x
    have hh : (a.minus b).linear = fun i => a.linear i - b.linear i := by
      funext i; simp [linear,minus]
    dsimp only
    rw [hh,first_sub,second_sub,he,he']
    simp only [minus,Cub.val_sub]
    ring

theorem Tracks.times_ok (ha : a.Tracks f) (hb : b.Tracks g) :
    (a.times b).Tracks (fun x => f x * g x) := by
  have h0 := hb.origin
  obtain ⟨hf,A,hA,hA0,he⟩ := ha
  obtain ⟨hg,B,hB,hB0,he'⟩ := hb
  refine ⟨hf.mul hg,fun x i j => g x*A x i j + (a.val.val+first a.linear x)*B x i j +
    a.linear i * b.linear j,?_,?_,?_⟩
  · intro i j
    exact ((hg.mul (hA i j)).add
      ((continuous_const.add (first_continuous _)).mul (hB i j))).add continuous_const
  · simp [hA0,hB0,h0,times,linear,first]
  · intro x
    have hh : (a.times b).linear = fun i => b.val.val*a.linear i+a.val.val*b.linear i := by
      funext i; simp [linear,times]
    dsimp only
    rw [hh,first_add,first_scale,first_scale,second_add,second_add,second_scale,second_scale,
      first_outer,he,he']
    simp only [times,Cub.val_mul]
    ring

end Jet


structure Expr where
  f : V → ℝ
  j : Jet
  ok : j.Tracks f

namespace Expr

def const (v : Cub) : Expr := ⟨fun _ => v.val, .atom v, Jet.atom_ok v⟩
def num (n : ℤ) : Expr := const (Cub.ofInt n)
def root : Expr := const Cub.root
def var (i : Idx) : Expr := ⟨fun x => x i,.variableAt i,Jet.variable_ok i⟩

instance : Add Expr := ⟨fun a b =>
  ⟨fun x => a.f x+b.f x,a.j.plus b.j,a.ok.plus_ok b.ok⟩⟩

instance : Sub Expr := ⟨fun a b =>
  ⟨fun x => a.f x-b.f x,a.j.minus b.j,a.ok.minus_ok b.ok⟩⟩

instance : Mul Expr := ⟨fun a b =>
  ⟨fun x => a.f x*b.f x,a.j.times b.j,a.ok.times_ok b.ok⟩⟩

theorem continuous (a : Expr) : Continuous a.f := a.ok.1

@[simp] theorem f_const (v : Cub) (x : V) : (const v).f x = v.val := rfl
@[simp] theorem f_num (n : ℤ) (x : V) : (num n).f x = n := Cub.val_ofInt n
@[simp] theorem f_root (x : V) : root.f x = c := Cub.val_root
@[simp] theorem f_var (i : Idx) (x : V) : (var i).f x = x i := rfl
@[simp] theorem f_add (a b : Expr) (x : V) : (a+b).f x = a.f x + b.f x := rfl
@[simp] theorem f_sub (a b : Expr) (x : V) : (a-b).f x = a.f x - b.f x := rfl
@[simp] theorem f_mul (a b : Expr) (x : V) : (a*b).f x = a.f x * b.f x := rfl

end Expr
end
end Pessimal.Near.Basis7

