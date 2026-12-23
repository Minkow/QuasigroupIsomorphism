import Quasigroup.RebuiltConclusion
import Lean

/-!
Regression check on elaborated declarations. Follow project-local references
in types and values for the theorem. For the three outputs, follow value
references and stop at theorems. Value references include implicit arguments
and proof terms. Neither mode is an execution trace or a bit-cost estimate.
-/
open Lean Elab Command

private abbrev ProjectInfo := Std.HashMap Name ConstantInfo

private def walk (items : ProjectInfo) (entry : Name) (proofs : Bool) : NameSet := Id.run do
  let mut todo := #[entry]
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if found.contains n then continue
    let some c := items[n]? | continue
    found := found.insert n
    let refs := if proofs then c.getUsedConstantsAsSet else
      match c with
      | .thmInfo _ => ({} : NameSet)
      | _ => match c.value? true with
        | none => {}
        | some e => e.getUsedConstantsAsSet
    for ref in refs do
      if items.contains ref && !found.contains ref then todo := todo.push ref
  return found

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut items : ProjectInfo := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`Quasigroup).isPrefixOf m do continue
    for decl in env.header.moduleData[i]!.constants do
      items := items.insert decl.name decl
  for entry in [`QIso.Rebuilt.concrete, `QIso.Rebuilt.answer,
      `QIso.Rebuilt.total, `QIso.Rebuilt.aggregate] do
    let full := entry == `QIso.Rebuilt.concrete
    let found := walk items entry full
    let route := [`QIso.FibreWindow.run, `QIso.AxisReturn.finish, `QIso.AxisReturn.reads,
      `QIso.AxisReturn.invoice, `QIso.AxisScale.execute, `QIso.AxisScale.resolve,
      `QIso.AxisScale.priced, `QIso.AxisWitness.menu,
      `QIso.SourcePlan.walk, `QIso.SourcePlan.advance, `QIso.SourcePlan.examine,
      `QIso.SourcePlan.schedule, `QIso.SourcePlan.revision, `QIso.SourcePlan.byBlocks,
      `QIso.WindowRun.prepare, `QIso.WindowRun.layout, `QIso.WindowRun.seeds,
      `QIso.WindowRun.solve, `QIso.WindowRun.Output.location, `QIso.WindowRun.equal,
      `QIso.WindowRun.Input.finish, `QIso.WindowRun.Input.generated]
    let checks := if full then [`QIso.FibreTrail.vanishes, `QIso.AxisScreen.residual,
      `QIso.KnownBoard.Laws, `QIso.Adic.PrimePowers.zero,
      `QIso.SourcePlan.charged, `QIso.SourcePlan.reserve, `QIso.SourcePlan.pass,
      `QIso.WindowRun.ticket_le, `QIso.WindowRun.Models.finish, `QIso.WindowRun.reliable,
      `QIso.WindowRun.bound_eq] else []
    let count := if entry == `QIso.Rebuilt.answer then [] else
      [`QIso.Rebuilt.source, `QIso.SourcePlan.scans, `QIso.SourcePlan.visits,
       `QIso.WindowRun.ticket, `QIso.WindowRun.priceSlots]
    for n in route ++ checks ++ count do
      unless found.contains n do throwError "{entry} has lost the dependency on {n}"
    for n in [`QIso.FibreLeaf.small, `QIso.FibreLeaf.semantic, `QIso.FibreWindow.residual,
        `QIso.FibreResidual.dispatch, `QIso.Agenda.Route.choose, `QIso.Agenda.agenda,
        `QIso.Geometry.OrbitData.at_scale] do
      if found.contains n then throwError "{entry} refers to {n}"
    let mut modules : NameSet := {}
    for n in found do
      if let some i := env.getModuleIdxFor? n then
        modules := modules.insert env.header.moduleNames[i.toNat]!
    logInfo m!"Axis path {entry} checked. {found.toList.length} declarations in {modules.toList.length} modules."

def main : IO Unit := pure ()

