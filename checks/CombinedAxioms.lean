import Quasigroup
import Supplement
import Lean

/-!
Check every project declaration transitively, including private and
generated names. Hypotheses of a theorem do not count as axioms.
-/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut all : Array Name := #[]
  let mut modules := 0
  let mut frozen := 0
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    unless (`Quasigroup).isPrefixOf n || (`Supplement).isPrefixOf n do continue
    if n == `Quasigroup || n == `Supplement then continue
    modules := modules + 1
    if (`Quasigroup).isPrefixOf n then frozen := frozen + 1
    else IO.println s!"SOURCE {n}"
    for c in env.header.moduleData[i]!.constants do
      if c.isAxiom || getOriginalConstKind? env c.name == some .axiom then
        throwError "Project axiom {c.name}"
      all := all.push c.name
  if frozen != 4754 || modules ≤ frozen then throwError "Incomplete inventory"
  let task : CollectAxioms.M Unit := all.forM CollectAxioms.collect
  let (_, audit) := (task.run env).run {}
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless permitted.contains ax do throwError "Disallowed axiom {ax}"
  IO.println s!"AXIOMS PASS {modules} modules, {all.size} declarations including generated names"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"

#print axioms QIso.Supplement.small_index
#print axioms QIso.Supplement.primitive_of_classification
#print axioms QIso.Supplement.automorphisms_of_generators
#print axioms QIso.Supplement.projective_of_rows
#print axioms QIso.Supplement.Inputs.representations
#print axioms QIso.Supplement.Inputs.concrete

#print axioms QIso.Supplement.Inputs.colored
