module

public meta import Emit
public meta import Lean

public meta section

open Lean

namespace PackingProof

/-- Schedule independent modules in a single process. The starting
    environment contains imports only. Every worker uses synchronous
    kernel checking. A failed check must never write a module. -/
def runOne (ctx : Core.Context) (initial : Core.State) (folder : String)
    (width id : Nat) : IO Unit := do
  let name := s!"B{id}"
  let file := s!"{folder}/Data/{name}.bin"
  let out := s!"{folder}/Blocks/{name}.olean"
  let ok := s!"{folder}/logs/{name}.ok"
  let start ← IO.monoMsNow
  unless !(Elab.async.get ctx.options) do
    throw <| IO.userError "use synchronous checking"
  let init := { initial with env := initial.env.setMainModule ((`Blocks).str name) }
  IO.println s!"{name} start"
  let (_,s) ← Core.CoreM.toIO (emitFile file width) ctx init
  if s.messages.hasErrors then
    throw <| IO.userError s!"Lean reported errors while checking {name}"
  Lean.writeModule s.env out
  let msg := s!"{name} checked in {(← IO.monoMsNow)-start} ms"
  IO.FS.writeFile ok (msg ++ "\n")
  IO.println msg

def runWorkers (folder : String) (width : Nat) (jobs : List (List Nat)) : CoreM Unit := do
  let ctx ← read
  let st ← get
  let tasks ← jobs.mapM fun ids => IO.asTask do
    for id in ids do
      runOne ctx st folder width id
  for task in tasks do
    match task.get with
    | .ok () => pure ()
    | .error e => throwError "module build failed: {e}"

end PackingProof
