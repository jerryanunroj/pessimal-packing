module
public meta import Lean
public import Certificate.Tree
public meta import Certificate.Tree
public meta section

open Lean Pessimal.Cert

namespace PackingProof

def nl := mkRawNatLit
def zl (n : Int) : Expr :=
  if n < 0 then mkApp (mkConst ``Int.negSucc) (nl (n.natAbs-1))
  else mkApp (mkConst ``Int.ofNat) (nl n.natAbs)
def bl (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def rangeExpr (r : Pessimal.Cert.Range) := mkApp2 (mkConst ``Pessimal.Cert.Range.mk) (zl r.lo) (zl r.hi)
def boxExpr (b : Box) :=
  mkApp7 (mkConst ``Box.mk) (rangeExpr b.d) (rangeExpr b.x) (rangeExpr b.y)
    (rangeExpr b.a) (rangeExpr b.b) (rangeExpr b.c) (rangeExpr b.h)

def ns (l : List Nat) : Expr :=
  l.foldr (fun x xs => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (nl x) xs)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

def treeExpr : Tree → Expr
  | .empty => mkConst ``Tree.empty
  | .leaf r => mkApp (mkConst ``Tree.leaf) (ns r)
  | .fork j l r => mkApp3 (mkConst ``Tree.fork) (nl j) (treeExpr l) (treeExpr r)

def proof (oct : Bool) (b : Box) (t : Tree) : Expr :=
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (bl true)
  mkApp4 (mkConst ``Covered.direct) (bl oct) (boxExpr b) (treeExpr t) refl

def covered (oct : Bool) (b : Box) := mkApp2 (mkConst ``Covered) (bl oct) (boxExpr b)

def theoremAt (name : Name) (type value : Expr) : CoreM Unit := do
  let (type,value) := Lean.ShareCommon.shareCommon (type,value)
  addDecl (.thmDecl { name, levelParams := [], type, value })

def byte (data : ByteArray) (p : Nat) : Nat := data[p]!.toNat

def row (data : ByteArray) (p : Nat) : Nat × Nat := Id.run do
  let w := if byte data p == 2 then 6 else 33
  let mut v := 0
  for k in [:w] do v := v*256 + byte data (p+w-1-k)
  return (v,p+w)


/- Proof generation is metaprogramming. Each output declaration, including
   the equality used by Covered.direct, is type-checked by the kernel. -/
inductive Batch where
  | part (t : Tree) (size : Nat)
  | fork (axis : Nat) (l r : Batch)

instance : Inhabited Batch := ⟨.part .empty 1⟩

def combine (width j : Nat) (a b : Batch) : Batch :=
  match a,b with
  | .part l m, .part r n =>
      if m+n ≤ width then .part (.fork j l r) (m+n) else .fork j a b
  | _,_ => .fork j a b

partial def tree (data : ByteArray) (p width : Nat) : Batch × Nat × Nat := Id.run do
  let code := byte data p
  if code == 0 then return (.part .empty 2,p+1,0)
  if code < 8 then
    let (l,q,m) := tree data (p+1) width
    let (r,s,n) := tree data q width
    return (combine width (code-1) l r, s, m+n)
  let mut q := p+1
  let mut ws := []
  for _ in [:code-7] do
    let (w,s) := row data q
    ws := w::ws
    q := s
  return (.part (.leaf ws) (code-5),q,code-7)

def forkProof (oct : Bool) (b : Box) (a : Nat) (l r : Expr) : Expr :=
  mkApp5 (mkConst ``Covered.fork) (bl oct) (boxExpr b) (nl a) l r

def innerName (name : Name) (id : Nat) : CoreM Name := do
  if id == 1 then return name
  return mkPrivateName (← getEnv) (name.str s!"d{id}")

def Batch.emit (self : Batch) (name : Name) (k : Nat) (oct : Bool) (b : Box) :
    CoreM Expr := do
  let nm ← innerName name k
  let pf ← match self with
    | .part t _ => pure (proof oct b t)
    | .fork j a c => do
       let z := b.tight oct
       let l ← a.emit name (2*k) oct (z.cover j true)
       let r ← c.emit name (2*k+1) oct (z.cover j false)
       pure (forkProof oct b j l r)
  theoremAt nm (covered oct b) pf
  return mkConst nm

def partName (id : Nat) : Name := Name.mkSimple s!"boundaryBox{id}"

def word (d : ByteArray) (i : Nat) : Nat :=
  byte d i + 256*(byte d (i+1) + 256*(byte d (i+2) + 256*byte d (i+3)))

def emitFile (file : String) (width : Nat) : CoreM Unit := do
  let d ← IO.FS.readBinFile file
  let mut count := 0
  let mut atPos := 0
  let mut pieces := 0
  let start ← IO.monoMsNow
  while atPos < d.size do
    let id := word d atPos
    let part := byte d (atPos+4)
    let oct := part == 16
    let len := byte d (atPos+5)
    let mut b := root oct part
    atPos := atPos + 6
    for _ in [:len] do
      let v := byte d atPos
      b := (b.tight oct).cover (v%8) (v<8)
      atPos := atPos + 1
    let (batch,stop,m) := tree d atPos width
    let _ ← batch.emit (partName id) 1 oct b
    count := count + m
    atPos := stop
    pieces := pieces + 1
  unless atPos == d.size do throwError "truncated data"
  IO.println s!"checked {pieces} pieces, {count} rows in {(← IO.monoMsNow)-start} ms"

def rootName (part : Nat) : Name := Name.mkSimple s!"closedRange{part}"

partial def join (d : ByteArray) (pos part k : Nat) (oct : Bool) (b : Box) :
    CoreM (Expr × Nat) := do
  let j := byte d pos
  if j == 0 then
    let x := mkConst (partName (word d (pos+1)))
    if k == 1 then theoremAt (rootName part) (covered oct b) x
    return (x,pos+5)
  let a := j-1
  let z := b.tight oct
  let (l,p) ← join d (pos+1) part (2*k) oct (z.cover a true)
  let (r,q) ← join d p part (2*k+1) oct (z.cover a false)
  let nm ← innerName (rootName part) k
  theoremAt nm (covered oct b) (forkProof oct b a l r)
  return (mkConst nm,q)

def mergeFile (file : String) (part : Nat) : CoreM Unit := do
  let d ← IO.FS.readBinFile file
  let oct := part == 16
  let start ← IO.monoMsNow
  let (_,stop) ← join d 0 part 1 oct (root oct part)
  unless stop == d.size do throwError "extra or missing data"
  IO.println s!"root {part} in {(← IO.monoMsNow)-start} ms"

end PackingProof
