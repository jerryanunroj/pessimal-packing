module

public import Certificate.Roots
public import Blocks.R0
public import Blocks.R1
public import Blocks.R2
public import Blocks.R3
public import Blocks.R4
public import Blocks.R5
public import Blocks.R6
public import Blocks.R7
public import Blocks.R8
public import Blocks.R9
public import Blocks.R10
public import Blocks.R11
public import Blocks.R12
public import Blocks.R13
public import Blocks.R14
public import Blocks.R15
public import Blocks.R16

@[expose] public section

namespace Pessimal.Cert

/-- The small and large subdivisions together. This module uses only
the initial Lean library, the integer definitions and the checked trees. -/
theorem verified : Verified :=
  Paper.verified_of_roots
    closedRange0 closedRange1 closedRange2 closedRange3
    closedRange4 closedRange5 closedRange6 closedRange7
    closedRange8 closedRange9 closedRange10 closedRange11
    closedRange12 closedRange13 closedRange14 closedRange15 closedRange16

#print axioms verified

end Pessimal.Cert
