import Lean
import Pessimal

/- Import with bodies available, including private declarations. Walk
the actual constant dependencies of every project theorem. The separate
large proof has a per-block read-back in kernel/Scan.lean. -/
open Lean

private def localModules : List Name := [
  `Pessimal, `Packing, `Heptagon, `KernelH, `Near, `Universal, `Certificate,
  `Tests, `Example, `Three, `Averaging, `Comparison,
  `Manuscript, `PeriodicStars, `PeriodicMesh, `PeriodicArea]

private def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/- Verify the separation of the two global proofs, and that the proof
of the universal bound really passes through the real finite lemma. -/
private def route (env : Environment) (start : Name) (required forbidden : List Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  let mut todo := #[start]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "absent declaration: {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for n in required do
    unless seen.contains n do throwError "{start} does not use {n}"
  for n in forbidden do
    if seen.contains n then throwError "{start} unexpectedly uses {n}"
  IO.println s!"Dependencies of {start} include {required}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  route env ``Pessimal.Manuscript.theorem_one
    [``Pessimal.Averaging.H7.paired_transfer, ``Pessimal.Averaging.H7.paired_unique]
    [``Heptagon.family_optimal, ``Pessimal.Seven.unique]
  route env ``Pessimal.Manuscript.theorem_one_by_windows
    [``Heptagon.family_optimal, ``Pessimal.Seven.unique]
    [``Pessimal.Averaging.H7.paired_transfer, ``Pessimal.Averaging.H7.paired_unique]
  route env ``Pessimal.Manuscript.corollary
    [``Pessimal.Seven.local_double_all, ``Pessimal.Seven.local_construction] []
  route env ``Pessimal.Manuscript.theorem_two_of_coverage
    [``Pessimal.Cert.Verified.closed_coverage, ``Pessimal.Cert.ClosedCoverage.area_bound,
     ``Pessimal.Cert.Marked.strict_range, ``Pessimal.Tests.exclusion,
     ``Pessimal.universal_from_strict_outer] []
  route env ``Pessimal.Seven.Three.strict_if_long
    [``Heptagon.Local.Metrics.alternative, ``Heptagon.Local.flow_bound]
    [``Pessimal.Seven.Three.local_area_bound, ``Heptagon.local_area_bound]
  let mut todo := #[]
  let mut modules := 0
  let mut publicNames : Std.HashSet String := {}
  for m in env.header.moduleNames, info in env.header.moduleData do
    if localModules.contains m.getRoot then
      modules := modules+1
      for c in info.constants do
        match c with
        | .thmInfo h =>
          todo := todo.push h.name
          unless isPrivateName h.name do publicNames := publicNames.insert h.name.toString
        | .axiomInfo h => throwError "unexpected project postulate: {h.name}"
        | _ => pure ()
  let initial := todo.size
  unless initial > 0 do throwError "no project theorems"
  let mut seen : Std.HashSet Name := {}
  let mut base : Std.HashSet Name := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throwError "absent declaration: {name}"
    match c with
    | .axiomInfo h =>
      unless allowed.contains h.name do
        throwError "unexpected axiom: {h.name}"
      base := base.insert h.name
    | _ => pure ()
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for a in allowed do
    unless base.contains a do throwError "dependency walk missed {a}"
  if let some path ← IO.getEnv "PESSIMAL_TARGETS" then
    let lines := publicNames.toArray.qsort (· < ·)
    IO.FS.writeFile path (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"Project modules: {modules}"
  IO.println s!"Theorem declarations including generated auxiliaries: {initial} ({publicNames.size} distinct public names)"
  IO.println s!"Reachable declarations: {seen.size}"
  IO.println s!"Axioms: {allowed}"

#print axioms Pessimal.Manuscript.theorem_one
#print axioms Pessimal.Manuscript.theorem_one_by_windows
#print axioms Pessimal.Manuscript.corollary
#print axioms Pessimal.Manuscript.theorem_two_of_finite_lemma
#print axioms Pessimal.Manuscript.theorem_two_of_coverage
#print axioms Pessimal.Manuscript.interval_of_coverage
#print axioms Pessimal.Averaging.H7.regular_heptagon
#print axioms Pessimal.Averaging.H7.equality_everywhere
#print axioms Pessimal.Seven.regular_heptagon_all
#print axioms Pessimal.Seven.local_corollary_all
#print axioms Pessimal.Seven.Three.local_area_bound
#print axioms Pessimal.Seven.Three.short_continuous
#print axioms Pessimal.Seven.Three.short_isometry
#print axioms Pessimal.Seven.Three.transfer_cap
#print axioms Pessimal.Seven.Three.strict_if_long
#print axioms Pessimal.Seven.Three.ShortMinimum.contacts
#print axioms Pessimal.Seven.Three.ContactTriple.patterns
#print axioms Heptagon.ShortEdge.Balanced.minimum
#print axioms Heptagon.ShortEdge.Table.table_two
#print axioms Heptagon.ShortEdge.Table.coefficient_calculation
#print axioms Pessimal.Body.dlDensity_eq
#print axioms Pessimal.Body.two_inscribed_rectangles
#print axioms Pessimal.Cert.octagon_checked
#print axioms Pessimal.Paper.verified_of_roots
#print axioms Pessimal.Cert.Verified.closed_coverage
#print axioms Pessimal.Paper.universal_bound
#print axioms Pessimal.Paper.strict_infimum
#print axioms Pessimal.Paper.gap
