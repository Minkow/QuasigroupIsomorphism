import Quasigroup
import Lean

/-!
Traverse every declaration in every project module, including private
and generated declarations, using Lean's own CollectAxioms traversal with
a shared visited set. Only the three standard foundational axioms are
permitted. This check makes no assertion about hypotheses in statements.
-/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut all : Array Name := #[]
  let mut modules := 0
  let mut rows : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Quasigroup).isPrefixOf mod do continue
    let info := env.header.moduleData[i]!
    modules := modules + 1
    for decl in info.constants do
      let n := decl.name
      all := all.push n
      if decl.isAxiom || getOriginalConstKind? env n == some .axiom then
        throwError "Project declaration {n} is an axiom"
      if wasOriginallyTheorem env n && !n.isInternal && (`QIso).isPrefixOf n then
        if let some loc ← findDeclarationRanges? n then
          rows := rows.push s!"{mod}\t{loc.selectionRange.pos.line}\t{n}"
  if modules ≤ 1 || all.isEmpty || rows.isEmpty then
    throwError "No project declarations found"
  let task : CollectAxioms.M Unit := all.forM CollectAxioms.collect
  let (_, audit) := (task.run env).run {}
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless permitted.contains ax do
      throwError "Disallowed axiom {ax}"
  for s in rows.qsort (· < ·) do
    IO.println s
  IO.println s!"PASS   {modules - 1} source modules plus umbrella, {all.size} declarations including generated names"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"
