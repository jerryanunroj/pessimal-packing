module

public import Three.Shapes

@[expose] public section

/- The labeled and unlabeled model triangles from Section 2.
   A single isometry acts on all three filled heptagons. -/
namespace Pessimal.Seven.Three
noncomputable section
open Heptagon Heptagon.ShortEdge Real Set
open scoped ComplexConjugate

def model : Set (Set ℂ) := {H, translate horizontal H, Pessimal.turn offset H}

def Ordered (A B C : Set ℂ) : Prop :=
  ∃ e : ℂ ≃ᵢ ℂ, e '' H = A ∧ e '' translate horizontal H = B ∧ e '' Pessimal.turn offset H = C

def Congruent (A B C : Set ℂ) : Prop :=
  ∃ e : ℂ ≃ᵢ ℂ, (fun K => e '' K) '' model = {A,B,C}

theorem map_model {e : ℂ ≃ᵢ ℂ} {x : ℂ} {θ : ℝ} {rev : Bool}
    (hf : ∀ z, e z = x + unit θ * reflect rev z) :
    e '' H = closedCopy (θ+t) (toPt x) ∧
    e '' translate horizontal H = closedCopy (θ+t) (toPt (x + unit θ * horizontal)) ∧
    e '' Pessimal.turn offset H =
      closedCopy θ (toPt (x + unit θ * reflect rev offset)) := by
  refine ⟨map_H hf,?_,?_⟩
  · let f := (IsometryEquiv.addLeft horizontal).trans e
    have h (z : ℂ) : f z = (x + unit θ * horizontal) + unit θ * reflect rev z := by
      change e (horizontal + z) = _
      have hn : conj horizontal = horizontal := by apply Complex.ext <;> simp [horizontal]
      rw [hf]
      cases rev <;> simp [reflect,hn,mul_add,add_assoc]
    rw [translate,image_image]
    exact map_H h
  · let f := (IsometryEquiv.addLeft offset).trans e
    have h (z : ℂ) : f z =
        (x + unit θ * reflect rev offset) + unit θ * reflect rev z := by
      change e (offset + z) = _
      rw [hf]
      cases rev <;> simp [reflect,mul_add,add_assoc]
    have ho : Pessimal.turn offset H = translate offset regular := by
      rw [H_eq,Pessimal.turn,Pessimal.turn,translate,image_image]
      simp
    rw [ho,translate,image_image]
    exact map_regular h

variable {ω : Pt → ℝ} {p q r : Pt} {A B C : Set ℂ}

private theorem base_position (θ : ℝ) :
    q = toPt (p.asC + unit θ * horizontal) ↔
      q.x-p.x = d*cos θ ∧ q.y-p.y = d*sin θ := by
  simp only [Pt.ext_iff,toPt,Pt.asC,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,unit,horizontal]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private theorem apex_position (θ : ℝ) :
    (∃ rev : Bool, r = toPt (p.asC + unit θ * reflect rev offset)) ↔
    ((r.x-p.x = X*cos θ-Y*sin θ ∧ r.y-p.y = X*sin θ+Y*cos θ) ∨
     (r.x-p.x = X*cos θ+Y*sin θ ∧ r.y-p.y = X*sin θ-Y*cos θ)) := by
  simp only [Bool.exists_bool,Pt.ext_iff,toPt,Pt.asC,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,unit,offset,reflect,Bool.false_eq_true,ite_false,ite_true,Complex.conj_re,
    Complex.conj_im]
  apply or_congr <;> constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem marked_iff :
    Marked ω p q r ↔ Ordered (closedCopy (ω p) p) (closedCopy (ω q) q) (closedCopy (ω r) r) := by
  constructor
  · rintro ⟨θ,hp,hq,hr,hx,hy,ha⟩
    have eq := (base_position (p := p) (q := q) θ).mpr ⟨hx,hy⟩
    obtain ⟨rev,er⟩ := (apex_position (p := p) (r := r) θ).mpr ha
    obtain ⟨e,he⟩ := make_isometry p.asC θ rev
    obtain ⟨h₁,h₂,h₃⟩ := map_model he
    rw [toPt_asC] at h₁
    exact ⟨e,h₁.trans (same_copy hp.symm _),
      h₂.trans (copy_iff.mpr ⟨eq.symm,hq.symm⟩),h₃.trans (copy_iff.mpr ⟨er.symm,hr.symm⟩)⟩
  · rintro ⟨e,h₁,h₂,h₃⟩
    obtain ⟨θ,rev,he⟩ := decompose e
    obtain ⟨m₁,m₂,m₃⟩ := map_model he
    obtain ⟨ep,hp⟩ := copy_iff.mp (h₁.symm.trans m₁)
    obtain ⟨eq,hq⟩ := copy_iff.mp (h₂.symm.trans m₂)
    obtain ⟨er,hr⟩ := copy_iff.mp (h₃.symm.trans m₃)
    rw [← show p.asC = e 0 by rw [ep,asC_toPt]] at eq er
    have hb := (base_position θ).mp eq
    exact ⟨θ,hp,hq,hr,hb.1,hb.2,(apex_position θ).mp ⟨rev,er⟩⟩

private theorem triples_iff {T : Type*} {a b c x y z : T}
    (h₁ : x ≠ y) (h₂ : y ≠ z) (h₃ : z ≠ x) :
    ({a,b,c} : Set T) = {x,y,z} ↔
      (a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=x ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨
      (a=z ∧ b=y ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y) ∨ (a=x ∧ b=z ∧ c=y) := by
  constructor
  · intro h
    have ax : x=a ∨ x=b ∨ x=c := by
      simpa using (show x ∈ ({a,b,c} : Set T) from by rw [h]; simp)
    have ay : y=a ∨ y=b ∨ y=c := by
      simpa using (show y ∈ ({a,b,c} : Set T) from by rw [h]; simp)
    have az : z=a ∨ z=b ∨ z=c := by
      simpa using (show z ∈ ({a,b,c} : Set T) from by rw [h]; simp)
    rcases ax with rfl|rfl|rfl <;> rcases ay with rfl|rfl|rfl <;>
      rcases az with rfl|rfl|rfl <;> first | contradiction | simp
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> ext u <;> simp only [mem_insert_iff,
          mem_singleton_iff] <;> tauto

theorem congruent_iff (hab : A ≠ B) (hbc : B ≠ C) (hca : C ≠ A) :
    Congruent A B C ↔
      Ordered A B C ∨ Ordered B A C ∨ Ordered B C A ∨
      Ordered C B A ∨ Ordered C A B ∨ Ordered A C B := by
  unfold Congruent Ordered model
  simp only [image_insert_eq,image_singleton,triples_iff hab hbc hca,exists_or]

theorem congruent_swap : Congruent A C B ↔ Congruent A B C := by
  have h : ({A,C,B} : Set (Set ℂ)) = {A,B,C} := by
    ext K
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rw [Congruent,Congruent,h]

end
end Pessimal.Seven.Three
