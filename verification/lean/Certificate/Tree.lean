module
public import Certificate.Rows

@[expose] public section

namespace Pessimal.Cert

inductive Tree where
  | empty
  | leaf (rows : List Nat)
  | fork (axis : Nat) (left right : Tree)

def check (oct : Bool) : Tree → Box → Bool
  | .empty, b =>
    let z := b.tight oct
    z.empty || decide (budget z.d oct ≤ 0)
  | .leaf ws, b => bundle ⟨oct, b.tight oct⟩ ws
  | .fork j l r, b =>
    let z := b.tight oct
    check oct l (z.cover j true) && check oct r (z.cover j false)

/-- A finite proof is allowed to be split between modules. -/
inductive Covered (oct : Bool) : Box → Prop
  | direct (b : Box) (tree : Tree) (h : check oct tree b = true) : Covered oct b
  | fork (b : Box) (axis : Nat)
      (hl : Covered oct ((b.tight oct).cover axis true))
      (hr : Covered oct ((b.tight oct).cover axis false)) : Covered oct b

def Verified : Prop :=
  Covered true (root true 0) ∧ ∀ i : Fin 16, Covered false (root false i.val)

end Pessimal.Cert
