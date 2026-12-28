import LeanExport.Basic
import Pessimal

/- Optional additional check of the joining proofs. Read the modules as
data. Do not import any block, range or final theorem into the environment.

For each proof, abstract only its references to previously proved pieces
and steps. Compare the domain of each new binder with the type of the
referenced declaration and substitute back to recover the original term.
Check the resulting implication in the kernel and export it. The block
proofs are checked separately. This lets a second checker cover the
joining steps without repeating any of the large block computations. -/

open Lean

namespace Steps

abbrev Types := Std.HashMap Name Expr

def pieceName (i : Nat) := Name.mkSimple s!"boundaryBox{i}"

def inputs (id first count : Nat) (types : Types) : IO Types := do
  let f := s!"Blocks/B{id}.olean"
  let #[(pub,_)] ← readModuleDataParts #[f] | throw <| IO.userError s!"cannot read {f}"
  let mut table := types
  for c in pub.constants do
    unless c.levelParams.isEmpty && !table.contains c.name do
      throw <| IO.userError s!"bad input {c.name}"
    table := table.insert c.name c.type
  unless pub.constants.size == count do throw <| IO.userError s!"bad length for {f}"
  for j in [first:first+count] do
    let key := pieceName j
    unless table.contains key && !types.contains key do
      throw <| IO.userError s!"missing piece {key}"
  return table

def generalizeProof (h : TheoremVal) (table : Types) (dst : Name) : CoreM (Array Name) := do
  unless h.levelParams.isEmpty && !table.contains h.name && !(← getEnv).contains h.name do
    throwError "unexpected declaration {h.name}"
  let deps := h.value.getUsedConstants.filter table.contains
  let fresh := deps.map fun n => mkFVar ⟨n⟩
  let term := h.value.replace fun
    | .const n [] => if table.contains n then some (mkFVar ⟨n⟩) else none
    | _ => none
  let mut value := term.abstract fresh
  let mut type := h.type
  for n in deps.reverse do
    let ty := table[n]!
    value := mkLambda `premise .default ty value
    type := mkForall `premise .default ty type
  let mut v := value
  let mut t := type
  for n in deps do
    let .lam _ a b _ := v | throwError "missing proof binder in {dst}"
    let .forallE _ c d _ := t | throwError "missing premise in {dst}"
    unless a.equal table[n]! && c.equal table[n]! do throwError "domain mismatch at {n}"
    v := b.instantiate1 (mkConst n)
    t := d.instantiate1 (mkConst n)
  unless v.equal h.value && t.equal h.type do throwError "substitution failed at {h.name}"
  addDecl (.thmDecl { name := dst, levelParams := [], type, value })
  return deps

def readProofs (stem : String) : IO (Array TheoremVal) := do
  let f := stem ++ ".olean"
  let #[(pub,_),_,(priv,_)] ← readModuleDataParts #[f,f++".server",f++".private"]
    | throw <| IO.userError s!"cannot read {f}"
  let mut seen : Types := {}
  let mut proofs := #[]
  for c in priv.constants do
    let .thmInfo h := c | throw <| IO.userError s!"expected a proof for {c.name}"
    if !isPrivateName h.name then seen := seen.insert h.name h.type
    proofs := proofs.push h
  for c in pub.constants do
    let some ty := seen[c.name]? | throw <| IO.userError s!"missing proof {c.name}"
    unless ty.equal c.type do throw <| IO.userError s!"signature mismatch at {c.name}"
    seen := seen.erase c.name
  unless seen.isEmpty do throw <| IO.userError "incomplete public interface"
  -- ModuleData need not list the constants in dependency order.
  let mut pending : Std.HashSet Name := {}
  for h in proofs do pending := pending.insert h.name
  let mut rest := proofs.map fun h => (h,h.value.getUsedConstants.filter pending.contains)
  let mut out := #[]
  while !rest.isEmpty do
    let mut wait := #[]
    for (h,ds) in rest do
      if ds.any pending.contains then
        wait := wait.push (h,ds)
      else
        out := out.push h
        pending := pending.erase h.name
    unless wait.size < rest.size do throw <| IO.userError s!"cycle in {stem}"
    rest := wait
  return out

def nat (s : String) : CoreM Nat := do
  let some n := s.toNat? | throwError "expected a natural number"
  return n

def run : CoreM Unit := do
  if Elab.async.get (← getOptions) then throwError "need synchronous checking"
  let mut table : Types := {}
  let mut targets := #[]
  let some dir ← IO.getEnv "PESSIMAL_STEPS" | throwError "run through kernel/steps.py"
  let folder := System.FilePath.mk dir
  let index ← IO.FS.Handle.mk (folder / "steps.map") .write
  let mut given := 0
  let lines ← IO.FS.lines (folder / "steps.plan")
  for line in lines do
    match line.splitOn " " with
    | ["block",i,first,n] =>
      let count ← nat n
      table ← inputs (← nat i) (← nat first) count table
      given := given + count
    | ["step",stem,n] =>
      let proofs ← readProofs stem
      let expected ← nat n
      unless proofs.size == expected do
        throwError "{stem} has {proofs.size} proofs instead of {expected}"
      for h in proofs do
        let dst := (`JoinChecks).str s!"step{targets.size}"
        let deps ← generalizeProof h table dst
        table := table.insert h.name h.type
        targets := targets.push dst
        index.putStrLn (String.intercalate " " (dst.toString :: h.name.toString :: deps.toList.map Name.toString))
      IO.println s!"{stem} implications: {proofs.size}"
    | _ => throwError "bad plan"
  unless !targets.isEmpty && table.size == targets.size + given do throwError "bad totals"
  index.flush
  let env ← getEnv
  IO.FS.withFile (folder / "steps.ndjson") .write fun h =>
    IO.withStdout (IO.FS.Stream.ofHandle h) (LeanExport.dumpEnv env (some targets.toList))
  IO.println s!"Checked implications: {targets.size}. Input pieces: {given}."

end Steps

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM Steps.run
