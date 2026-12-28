import Lean
import Certificate.Tree

/- Optional read-back of the generated module files. This program
does not add declarations. It checks the public interfaces against the
actual private proofs and matches those proofs to the input trees.
Only a kernel replay checks the reductions at the leaves. -/
open Lean Pessimal.Cert

namespace Scan

abbrev Table := Std.HashMap Name ConstantInfo

def require' (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw <| IO.userError msg

def zExpr (n : Int) : Expr := match n with
  | .ofNat m => mkApp (mkConst ``Int.ofNat) (mkRawNatLit m)
  | .negSucc m => mkApp (mkConst ``Int.negSucc) (mkRawNatLit m)

def interval (s : Pessimal.Cert.Range) : Expr :=
  mkApp2 (mkConst ``Pessimal.Cert.Range.mk) (zExpr s.lo) (zExpr s.hi)

def box (b : Box) : Expr :=
  mkAppN (mkConst ``Box.mk) (#[b.d,b.x,b.y,b.a,b.b,b.c,b.h].map interval)

def flag (o : Bool) := if o then mkConst ``Bool.true else mkConst ``Bool.false

def num (d : ByteArray) (p : Nat) : Nat := d[p]!.toNat

def read (d : ByteArray) (p len : Nat) : Nat := Id.run do
  let mut w := 0
  for i in [:len] do w := w + (num d (p+i) <<< (8*i))
  return w

def list (d : ByteArray) (p n : Nat) : Expr × Nat := Id.run do
  let mut l := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  let mut q := p
  let cons := mkApp (mkConst ``List.cons [.zero]) (mkConst ``Nat)
  for _ in [:n] do
    let len := if num d q == 2 then 6 else 33
    l := mkApp2 cons (mkRawNatLit (read d q len)) l
    q := q + len
  return (l, q)

/-- Read the whole subtree inside one reflexivity proof. -/
partial def node (d : ByteArray) (p : Nat) : Expr × Nat × Nat := Id.run do
  match num d p with
  | 0 => return (mkConst ``Tree.empty,p+1,0)
  | i+1 =>
    if i < 7 then
      let (l,q,n) := node d (p+1)
      let (r,s,m) := node d q
      return (mkApp3 (mkConst ``Tree.fork) (mkRawNatLit i) l r,s,n+m)
    let (rows,q) := list d (p+1) (i-6)
    return (mkApp (mkConst ``Tree.leaf) rows,q,i-6)

def table (m : ModuleData) : IO Table := do
  let mut out : Table := {}
  require' (m.constants.size == m.constNames.size) "bad module"
  for a in m.constants, nm in m.constNames do
    require' (nm == a.name && a.levelParams.isEmpty && !out.contains nm) "bad declaration"
    out := out.insert nm a
  return out

def matchTables (pub priv : Table) : IO Unit := do
  for (nm,c) in priv do
    let .thmInfo _ := c | throw <| IO.userError s!"expected a proof for {nm}"
    if !isPrivateName nm then
      require' ((pub[nm]?.map (·.type)) == some c.type) "missing public type"
  for (nm,c) in pub do
    require' (!isPrivateName nm && (priv[nm]?.map (·.type)) == some c.type)
      "public/private type mismatch"

structure Index where
  mod : Name
  piece : Name
  oct : Bool
  data : ByteArray
  priv : Table

def Index.name (a : Index) (k : Nat) : Name :=
  if k == 1 then a.piece else
    ((`_private ++ a.mod).num 0 ++ a.piece).str s!"d{k}"

def refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

partial def visit (a : Index) (k p : Nat) (b : Box) : IO (Nat × Nat × Nat) := do
  let nm := a.name k
  let some (.thmInfo h) := a.priv[nm]? | throw <| IO.userError s!"absent proof: {nm}"
  let x := flag a.oct
  let y := box b
  unless h.type == mkApp2 (mkConst ``Covered) x y do
    throw <| IO.userError s!"wrong box: {nm}"
  if h.value.getAppFn == mkConst ``Covered.fork then
    let axis := num a.data p - 1
    let l := mkConst (a.name (2*k))
    let r := mkConst (a.name (2*k+1))
    unless num a.data p != 0 && axis < 7 &&
      h.value == mkApp5 (mkConst ``Covered.fork) x y (mkRawNatLit axis) l r do
      throw <| IO.userError s!"wrong split: {nm}"
    let z := b.tight a.oct
    let (q,c,i) ← visit a (2*k) (p+1) (z.cover axis true)
    let (s,e,j) ← visit a (2*k+1) q (z.cover axis false)
    return (s,c+e+1,i+j)
  let (t,q,m) := node a.data p
  unless h.value == mkApp4 (mkConst ``Covered.direct) x y t refl do
    throw <| IO.userError s!"wrong direct proof: {nm}"
  return (q,1,m)

def scan (folder data id : String) : IO Unit := do
  let nm := "B" ++ id
  let f := s!"{folder}/Blocks/{nm}.olean"
  let parts ← readModuleDataParts #[f,f++".server",f++".private"]
  let #[(m,_),_,(full,_)] := parts | throw <| IO.userError "missing module parts"
  let pub ← table m
  let priv ← table full
  matchTables pub priv
  let d ← IO.FS.readBinFile s!"{data}/Data/{nm}.bin"
  let mut p := 0
  let mut seen := 0
  let mut rows := 0
  let mut n := 0
  let mut first := 0
  while p < d.size do
    let i := read d p 4
    let j := num d (p+4)
    let oct := j == 16
    let path := num d (p+5)
    unless n > 0 do first := i
    require' (i == first+n && j <= 16) "unexpected piece"
    let a : Index := ⟨(`Blocks).str nm, .mkSimple s!"boundaryBox{i}",oct,d,priv⟩
    let mut b := root oct j
    for k in [:path] do
      let dir := num d (p+6+k)
      b := (b.tight oct).cover (dir%8) (dir < 8)
    let (q,c,r) ← visit a 1 (p+6+path) b
    p := q
    n := n+1
    seen := seen+c
    rows := rows+r
  require' (n != 0 && pub.size == n && seen == priv.size && p == d.size) "bad totals"
  IO.println s!"{nm} first={first} pieces={n} rows={rows} proofs={seen}"

/- Read an upper tree independently of Emit.join. Its leaves must
reference the consecutive public pieces for this range in order. -/
partial def visitJoin (a : Index) (k pos next : Nat) (b : Box) :
    IO (Expr × Nat × Nat × Nat) := do
  let code := num a.data pos
  let base := a.name k
  let x := flag a.oct
  let y := box b
  let (expected, p, stop, n) ← if code == 0 then do
    let id := read a.data (pos+1) 4
    require' (id == next) s!"expected piece {next}, got {id}"
    pure (mkConst (Name.mkSimple s!"boundaryBox{id}"),pos+5,next+1,0)
  else do
    require' (code ≤ 7) "invalid upper cut"
    let j := code-1
    let t := b.tight a.oct
    let (l,q,u,c) ← visitJoin a (2*k) (pos+1) next (t.cover j true)
    let (r,p,v,d) ← visitJoin a (2*k+1) q u (t.cover j false)
    pure (mkApp5 (mkConst ``Covered.fork) x y (mkRawNatLit j) l r,p,v,c+d)
  if code == 0 && k != 1 then return (expected,p,stop,n)
  let some (.thmInfo h) := a.priv[base]? | throw <| IO.userError s!"missing join {base}"
  require' (h.type == mkApp2 (mkConst ``Covered) x y && h.value == expected)
    s!"wrong join type or proof at {base}"
  return (mkConst base,p,stop,n+1)

def scanJoin (folder data id : String) (j first count : Nat) : IO Unit := do
  let nm := "R" ++ id
  let f := s!"{folder}/Blocks/{nm}.olean"
  let parts ← readModuleDataParts #[f,f++".server",f++".private"]
  let #[(m,_),_,(full,_)] := parts | throw <| IO.userError "missing module parts"
  let pub ← table m
  let priv ← table full
  matchTables pub priv
  let d ← IO.FS.readBinFile s!"{data}/Data/{nm}.bin"
  let oct := j == 16
  let name := Name.mkSimple s!"closedRange{j}"
  let a := Index.mk ((`Blocks).str nm) name oct d priv
  let (_,q,stop,n) ← visitJoin a 1 0 first (root oct j)
  require' (pub.size == 1 && pub.contains name && q == d.size && n == priv.size &&
    stop == first+count && n == max 1 (count-1)) "wrong upper tree totals"
  IO.println s!"{nm} first={first} pieces={count} proofs={n}"

end Scan

def main (args : List String) : IO Unit := do
  let folder :: data :: ids := args |
    throw <| IO.userError "usage: lean --run Scan.lean MODULE_DIR DATA_DIR BLOCK_ID..."
  for i in ids do
    match i.splitOn ":" with
    | [id,start,count] =>
      let some j := id.toNat? | throw <| IO.userError "bad range"
      let some x := start.toNat? | throw <| IO.userError "bad starting piece"
      let some n := count.toNat? | throw <| IO.userError "bad count"
      Scan.scanJoin folder data id j x n
    | _ => Scan.scan folder data i
