import Lean.Replay
import Lean.Util.Path

/-! Read each project module as data. Initialize a fresh environment
from the external imports alone, then submit the project declarations
to the Lean kernel. Keep this separate from source elaboration. -/
open Lean


abbrev Inventory := Std.HashMap Name ConstantInfo

def inductiveBlock (items : Inventory) (v : InductiveVal) : IO Declaration := do
  let types ← v.all.mapM fun n => do
    let some (ConstantInfo.inductInfo ind) := items[n]? | throw <| IO.userError s!"No inductive {n}"
    let ctors ← ind.ctors.mapM fun name => do
      let some (ConstantInfo.ctorInfo c) := items[name]? | throw <| IO.userError s!"No constructor {name}"
      return ({name, type := c.type} : Constructor)
    return ({name := n, type := ind.type, ctors} : InductiveType)
  return .inductDecl v.levelParams v.numParams types false

def collect (items : Inventory) : IO (Array (Declaration × Array Name)) := do
  let mut todo := #[]
  for (n, c) in items do
    let d ← match c with
      | .ctorInfo _ | .recInfo _ => continue
      | .inductInfo i =>
        if i.all.head? != some n then continue
        inductiveBlock items i
      | .thmInfo v => pure (Declaration.thmDecl v)
      | .defnInfo v => pure (Declaration.defnDecl v)
      | .opaqueInfo v => pure (Declaration.opaqueDecl v)
      | _ => throw <| IO.userError s!"Unexpected declaration {n}"
    let own := d.getTopLevelNames
    let req ← d.foldExprM (fun names e => pure (e.foldConsts names fun x seen =>
      if items.contains x && !own.contains x then seen.push x else seen)) (#[] : Array Name)
    todo := todo.push (d,req)
  return todo

def recheck (env : Environment) (items : Inventory) : IO Unit := do
  let mut queue ← collect items
  let mut ker := env.toKernelEnv
  -- An acyclic order exists after grouping mutual inductive blocks.
  for _ in [:queue.size] do
    if queue.isEmpty then break
    let mut rest := #[]
    for (d,req) in queue do
      if req.all (fun n => (ker.find? n).isSome) then
        match ker.addDeclCore 0 d none with
        | .ok out => ker := out
        | .error ex =>
          throw <| IO.userError s!"Rejected {d.getTopLevelNames} {← ex.toMessageData {} |>.toString}"
      else
        rest := rest.push (d,req)
    if rest.size == queue.size then
      throw <| IO.userError s!"Cannot order {rest[0]!.1.getTopLevelNames}"
    queue := rest
  if !queue.isEmpty then throw <| IO.userError "Incomplete dependency scan"
  for (n, c) in items do
    let some checked := ker.find? n | throw <| IO.userError s!"Missing {n}"
    unless checked.type == c.type && checked.levelParams == c.levelParams do
      throw <| IO.userError s!"Different type {n}"
    match c, checked with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw <| IO.userError s!"Constructor {n}"
    | .recInfo a, .recInfo b => unless a == b do throw <| IO.userError s!"Recursor {n}"
    | .inductInfo a, .inductInfo b =>
      unless a.numParams == b.numParams && a.numIndices == b.numIndices &&
          a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
          a.isRec == b.isRec && a.isReflexive == b.isReflexive && a.isUnsafe == b.isUnsafe do
        throw <| IO.userError s!"Inductive {n}"
    | .defnInfo _, .defnInfo _ | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
    | _, _ => throw <| IO.userError s!"Declaration kind {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, _) ← readModuleData (← findOLean `Quasigroup)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : NameSet := {}
  let mut modules : NameSet := {}
  let mut skipped := 0
  let mut duplicates : Array ConstantInfo := #[]
  let mut total := 0
  for i in root.imports do
    unless (`Quasigroup).isPrefixOf i.module do continue
    if modules.contains i.module then
      throw <| IO.userError s!"Duplicate module {i.module}"
    modules := modules.insert i.module
    let (info, _) ← readModuleData (← findOLean i.module)
    for dep in info.imports do
      unless (`Quasigroup).isPrefixOf dep.module do
        deps := deps.insert dep.module
    for c in info.constants do
      if c.isUnsafe || c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected nonlogical declaration {c.name}"
        skipped := skipped + 1
        continue
      total := total + 1
      if c.isAxiom then
        throw <| IO.userError s!"Non-replayable declaration {c.name}"
      if let some x := decls[c.name]? then
        unless (x matches .thmInfo _) && (c matches .thmInfo _) && x.type == c.type && x.levelParams == c.levelParams do
          throw <| IO.userError s!"Incompatible duplicate {c.name}"
        duplicates := duplicates.push c
        continue
      decls := decls.insert c.name c
  if modules.isEmpty || decls.isEmpty || !root.constants.isEmpty then
    throw <| IO.userError "Unexpected project inventory"
  IO.println s!"Skipped {skipped} compiler declarations"
  let imports := deps.toList.toArray.map fun n => ({module := n} : Import)
  let env ← importModules imports {} 0
  for name in env.header.moduleNames do
    if (`Quasigroup).isPrefixOf name then
      throw <| IO.userError s!"Project module in base environment {name}"
  for (n, c) in decls.toList do
    if let some x := env.find? n then
      unless (x matches .thmInfo _) && (c matches .thmInfo _) && x.type == c.type && x.levelParams == c.levelParams do
        throw <| IO.userError s!"Incompatible base declaration {c.name}"
      duplicates := duplicates.push c
      decls := decls.erase n
  for i in [:duplicates.size] do
    let .thmInfo t := duplicates[i]! | throw <| IO.userError "Expected duplicate theorem"
    let n := Name.num `RepeatProof i
    if decls.contains n || env.contains n then throw <| IO.userError s!"Used name {n}"
    decls := decls.insert n (.thmInfo { t with name := n, all := [n] })
  if total != decls.size then throw <| IO.userError "Count mismatch"
  IO.println s!"Rechecking {duplicates.size} coincident theorem declarations under fresh names"
  IO.println s!"Replaying {total} declarations from {modules.toList.length} modules"
  recheck env decls
  IO.println s!"KERNEL PASS {total} declarations"

