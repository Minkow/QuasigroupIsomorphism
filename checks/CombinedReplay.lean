import Replay

/-!
Use the kernel replay functions compiled from lean/checks/Replay.lean.
Read both projects as data. The base environment must contain neither
a Quasigroup nor a Supplement module. Coincident theorem bodies are
submitted under separate names, as in the frozen replay.
-/
open Lean

def inProject (n : Name) : Bool :=
  (`Quasigroup).isPrefixOf n || (`Supplement).isPrefixOf n

def replayBoth : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := #[`Quasigroup,`Supplement]
  let mut seen : NameSet := {}
  let mut deps : NameSet := {}
  let mut decls : Inventory := {}
  let mut duplicates : Array ConstantInfo := #[]
  let mut skipped := 0
  let mut base := 0
  let mut extra := 0
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let (info, _) ← readModuleData (← findOLean name)
    for dep in info.imports do
      if inProject dep.module then pending := pending.push dep.module
      else deps := deps.insert dep.module
    if name == `Quasigroup || name == `Supplement then
      unless info.constants.isEmpty do
        throw <| IO.userError s!"Unexpected declaration in umbrella {name}"
      continue
    for c in info.constants do
      if c.isUnsafe || c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected nonlogical declaration {c.name}"
        skipped := skipped + 1
        continue
      if c.isAxiom then throw <| IO.userError s!"Unexpected axiom {c.name}"
      if (`Quasigroup).isPrefixOf name then base := base + 1
      else extra := extra + 1
      if let some old := decls[c.name]? then
        unless (old matches .thmInfo _) && (c matches .thmInfo _) &&
            old.type == c.type && old.levelParams == c.levelParams do
          throw <| IO.userError s!"Incompatible duplicate {c.name}"
        duplicates := duplicates.push c
      else
        decls := decls.insert c.name c
  unless base == 59564 && extra > 0 do
    throw <| IO.userError s!"Unexpected inventory {base} + {extra}"
  let imports := deps.toList.toArray.map fun n => ({module := n} : Import)
  let env ← importModules imports {} 0
  for name in env.header.moduleNames do
    if inProject name then throw <| IO.userError s!"Project module in external base {name}"
  for (n,c) in decls.toList do
    if let some old := env.find? n then
      unless (old matches .thmInfo _) && (c matches .thmInfo _) &&
          old.type == c.type && old.levelParams == c.levelParams do
        throw <| IO.userError s!"Incompatible external declaration {n}"
      duplicates := duplicates.push c
      decls := decls.erase n
  for i in [:duplicates.size] do
    let .thmInfo t := duplicates[i]! | throw <| IO.userError "Expected duplicate theorem"
    let n := Name.num `RepeatProof i
    if decls.contains n || env.contains n then throw <| IO.userError s!"Used name {n}"
    decls := decls.insert n (.thmInfo { t with name := n, all := [n] })
  if decls.size != base + extra then throw <| IO.userError "Incomplete declaration inventory"
  IO.println s!"Skipped {skipped} compiler declarations"
  IO.println s!"Rechecking {duplicates.size} coincident theorems under fresh names"
  IO.println s!"Replaying {base} frozen and {extra} additional declarations"
  recheck env decls
  IO.println s!"KERNEL PASS {decls.size} declarations in {seen.toList.length - 2} modules"

#eval replayBoth
