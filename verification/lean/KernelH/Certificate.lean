module

public import KernelH.Verifier

@[expose] public section

/- Each tile lists its three edges. A row begins with the sign (true
   for positive) and the minimum n of the opposite angle x. Its three
   nodes are (z,x-n,2ρ) at the three vertices of the phase triangle.
   All the digit calculations below reduce in the Lean kernel. -/
namespace Heptagon.ShortEdge
namespace Table

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def t333_0 : Tile :=
  ⟨⟨false,2,⟨0,0,2⟩,⟨-1,1,0⟩,⟨-1,0,0⟩⟩,
   ⟨false,2,⟨-1,0,0⟩,⟨0,0,2⟩,⟨-1,1,0⟩⟩,
   ⟨false,2,⟨-1,1,0⟩,⟨-1,0,0⟩,⟨0,0,2⟩⟩⟩
theorem t333_0_ok : t333_0.verify = true := by decide +kernel

def t243_0 : Tile :=
  ⟨⟨false,0,⟨0,0,0⟩,⟨-1,1,0⟩,⟨-1,1,0⟩⟩,
   ⟨false,4,⟨-1,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩⟩,
   ⟨true,2,⟨-1,1,0⟩,⟨-1,0,0⟩,⟨0,0,0⟩⟩⟩
theorem t243_0_ok : t243_0.verify = true := by decide +kernel

def t423_0 : Tile :=
  ⟨⟨false,2,⟨0,0,2⟩,⟨-1,1,0⟩,⟨-1,1,0⟩⟩,
   ⟨false,2,⟨-1,0,0⟩,⟨0,0,2⟩,⟨-1,0,0⟩⟩,
   ⟨true,2,⟨-1,1,0⟩,⟨-1,0,0⟩,⟨0,0,2⟩⟩⟩
theorem t423_0_ok : t423_0.verify = true := by decide +kernel

def t113_0 : Tile :=
  ⟨⟨false,1,⟨0,1,2⟩,⟨1,0,0⟩,⟨1,1,0⟩⟩,
   ⟨false,1,⟨1,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,
   ⟨false,3,⟨1,0,0⟩,⟨1,1,0⟩,⟨0,1,0⟩⟩⟩
theorem t113_0_ok : t113_0.verify = true := by decide +kernel

def t221_0 : Tile :=
  ⟨⟨false,3,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨1,0,0⟩,⟨0,0,2⟩,⟨1,0,0⟩⟩,
   ⟨true,1,⟨1,0,0⟩,⟨1,1,0⟩,⟨0,1,2⟩⟩⟩
theorem t221_0_ok : t221_0.verify = true := by decide +kernel

def t133_0 : Tile :=
  ⟨⟨false,0,⟨0,1,0⟩,⟨0,0,0⟩,⟨-1,1,0⟩⟩,
   ⟨false,3,⟨0,0,0⟩,⟨-1,1,0⟩,⟨0,1,0⟩⟩,
   ⟨false,2,⟨0,1,2⟩,⟨1,1,0⟩,⟨1,0,0⟩⟩⟩
theorem t133_0_ok : t133_0.verify = true := by decide +kernel

def t133_1 : Tile :=
  ⟨⟨false,1,⟨0,0,0⟩,⟨-1,0,0⟩,⟨-1,1,0⟩⟩,
   ⟨false,3,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨0,1,2⟩,⟨1,0,0⟩,⟨0,0,2⟩⟩⟩
theorem t133_1_ok : t133_1.verify = true := by decide +kernel

def t133_2 : Tile :=
  ⟨⟨false,1,⟨0,0,0⟩,⟨-1,1,0⟩,⟨0,1,2⟩⟩,
   ⟨false,2,⟨0,1,0⟩,⟨1,1,0⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨0,1,2⟩,⟨0,0,2⟩,⟨-1,1,0⟩⟩⟩
theorem t133_2_ok : t133_2.verify = true := by decide +kernel

def t223_0 : Tile :=
  ⟨⟨false,2,⟨0,0,2⟩,⟨0,0,2⟩,⟨-1,1,0⟩⟩,
   ⟨false,2,⟨0,0,1⟩,⟨-1,0,0⟩,⟨0,0,2⟩⟩,
   ⟨true,2,⟨0,1,2⟩,⟨1,1,0⟩,⟨1,0,0⟩⟩⟩
theorem t223_0_ok : t223_0.verify = true := by decide +kernel

def t223_1 : Tile :=
  ⟨⟨false,2,⟨0,0,2⟩,⟨-1,1,0⟩,⟨-1,1,0⟩⟩,
   ⟨false,2,⟨0,0,1⟩,⟨0,0,2⟩,⟨1,0,0⟩⟩,
   ⟨true,2,⟨0,1,2⟩,⟨1,0,0⟩,⟨0,0,2⟩⟩⟩
theorem t223_1_ok : t223_1.verify = true := by decide +kernel

def t223_2 : Tile :=
  ⟨⟨false,2,⟨0,0,2⟩,⟨-1,1,0⟩,⟨0,0,2⟩⟩,
   ⟨false,2,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,
   ⟨true,2,⟨0,1,2⟩,⟨0,0,2⟩,⟨-1,1,0⟩⟩⟩
theorem t223_2_ok : t223_2.verify = true := by decide +kernel

def t223_3 : Tile :=
  ⟨⟨false,1,⟨0,1,2⟩,⟨0,1,2⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨0,0,1⟩,⟨1,0,0⟩,⟨0,0,0⟩⟩,
   ⟨true,3,⟨0,0,2⟩,⟨-1,0,0⟩,⟨-1,1,0⟩⟩⟩
theorem t223_3_ok : t223_3.verify = true := by decide +kernel

def t223_4 : Tile :=
  ⟨⟨false,1,⟨0,1,2⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨0,0,1⟩,⟨0,0,0⟩,⟨-1,0,0⟩⟩,
   ⟨true,3,⟨0,0,2⟩,⟨-1,1,0⟩,⟨0,1,0⟩⟩⟩
theorem t223_4_ok : t223_4.verify = true := by decide +kernel

def t223_5 : Tile :=
  ⟨⟨false,1,⟨0,1,2⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩,
   ⟨false,2,⟨0,0,1⟩,⟨-1,0,0⟩,⟨-1,0,0⟩⟩,
   ⟨true,3,⟨0,0,2⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩⟩
theorem t223_5_ok : t223_5.verify = true := by decide +kernel

def t241_0 : Tile :=
  ⟨⟨false,2,⟨0,0,0⟩,⟨-1,1,0⟩,⟨0,0,0⟩⟩,
   ⟨false,4,⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,
   ⟨true,0,⟨0,1,0⟩,⟨0,0,0⟩,⟨-1,1,0⟩⟩⟩
theorem t241_0_ok : t241_0.verify = true := by decide +kernel

def t241_1 : Tile :=
  ⟨⟨false,1,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,
   ⟨false,4,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,0,0⟩⟩,
   ⟨true,1,⟨0,0,0⟩,⟨-1,0,0⟩,⟨-1,1,0⟩⟩⟩
theorem t241_1_ok : t241_1.verify = true := by decide +kernel

def t421_0 : Tile :=
  ⟨⟨false,3,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,0,2⟩⟩,
   ⟨true,1,⟨0,0,0⟩,⟨-1,0,0⟩,⟨-1,1,0⟩⟩⟩
theorem t421_0_ok : t421_0.verify = true := by decide +kernel

def t421_1 : Tile :=
  ⟨⟨false,3,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,
   ⟨false,2,⟨0,0,0⟩,⟨0,0,2⟩,⟨-1,0,0⟩⟩,
   ⟨true,1,⟨0,0,0⟩,⟨-1,1,0⟩,⟨0,1,2⟩⟩⟩
theorem t421_1_ok : t421_1.verify = true := by decide +kernel

end Table
end Heptagon.ShortEdge
