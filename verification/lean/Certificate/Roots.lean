module

public import Certificate.Tree

@[expose] public section

namespace Pessimal.Paper

private theorem splitIndex {n : Nat} {P : Fin (n+1) → Prop}
    (zero : P ⟨0,Nat.zero_lt_succ _⟩) (step : ∀ i : Fin n, P i.succ) : ∀ i, P i := by
  rintro ⟨i,hi⟩
  cases i with
  | zero => exact zero
  | succ i => exact step ⟨i,Nat.lt_of_succ_lt_succ hi⟩

/-- Arguments follow the numbering of the closedRange theorems. -/
theorem verified_of_roots
    (r0 : Cert.Covered false (Cert.root false 0))
    (r1 : Cert.Covered false (Cert.root false 1))
    (r2 : Cert.Covered false (Cert.root false 2))
    (r3 : Cert.Covered false (Cert.root false 3))
    (r4 : Cert.Covered false (Cert.root false 4))
    (r5 : Cert.Covered false (Cert.root false 5))
    (r6 : Cert.Covered false (Cert.root false 6))
    (r7 : Cert.Covered false (Cert.root false 7))
    (r8 : Cert.Covered false (Cert.root false 8))
    (r9 : Cert.Covered false (Cert.root false 9))
    (r10 : Cert.Covered false (Cert.root false 10))
    (r11 : Cert.Covered false (Cert.root false 11))
    (r12 : Cert.Covered false (Cert.root false 12))
    (r13 : Cert.Covered false (Cert.root false 13))
    (r14 : Cert.Covered false (Cert.root false 14))
    (r15 : Cert.Covered false (Cert.root false 15))
    (r16 : Cert.Covered true (Cert.root true 0)) : Cert.Verified := by
  refine ⟨r16,?_⟩
  refine splitIndex r0 ?_
  refine splitIndex r1 ?_
  refine splitIndex r2 ?_
  refine splitIndex r3 ?_
  refine splitIndex r4 ?_
  refine splitIndex r5 ?_
  refine splitIndex r6 ?_
  refine splitIndex r7 ?_
  refine splitIndex r8 ?_
  refine splitIndex r9 ?_
  refine splitIndex r10 ?_
  refine splitIndex r11 ?_
  refine splitIndex r12 ?_
  refine splitIndex r13 ?_
  refine splitIndex r14 ?_
  refine splitIndex r15 ?_
  exact fun i => Fin.elim0 i

end Pessimal.Paper
