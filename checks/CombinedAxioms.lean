import Quasigroup
import Supplement
import Lean

/-!
Check every project declaration transitively, including private and
generated names. Hypotheses of a theorem do not count as axioms.
-/
open Lean Elab Command

/- Check the types of the four fields independently of the proof traversal. -/
section
open QIso QIso.Supplement
universe u v w
example (p : ℕ) [Fact p.Prime] : Tensor.Problem.NaturalAction.ProjectiveLaw.{u,v,w} p :=
  projective_law p
example (p : ℕ) [Fact p.Prime] : MatrixAutomorphismInput.{v} p := matrix_automorphisms p
example (p : ℕ) [Fact p.Prime] : RowIdentification.{v,w} p := recognize_rows p
example (size : Factors.PrimitiveSize.{v}) (two : Factors.PairGeneration.{v})
    (out : Factors.Schreier.{v}) (base : ∀ p : ℕ, [Fact p.Prime] → SmallBaseInput.{v} p) :
    Inputs.{v} := ⟨size,two,out,base⟩
example (p : ℕ) [Fact p.Prime] (two : Factors.PairGeneration.{v}) (base : SmallBaseInput.{v} p) :
    SmallIndexBound.{v} p := small_index p two base
end

/-- A dependency check on elaborated declarations. For a result we
follow its type and proof. For a search or reader we follow references
in values and stop at theorems, just as in the frozen axis check.
These are static references, including implicit arguments. -/
private def references (items : Std.HashMap Name ConstantInfo)
    (start : Name) (proofs : Bool) : NameSet := Id.run do
  let mut todo := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some decl := items[n]? | continue
    seen := seen.insert n
    let deps := if proofs then decl.getUsedConstantsAsSet else
      match decl with
      | .thmInfo _ => ({} : NameSet)
      | _ => match decl.value? true with
        | none => {}
        | some v => v.getUsedConstantsAsSet
    for m in deps do
      if items.contains m && !seen.contains m then todo := todo.push m
  return seen

private def paths (items : Std.HashMap Name ConstantInfo) : CommandElabM Unit := do
  let inspect (name : Name) (full : Bool) (need ban : List Name) : CommandElabM Unit := do
    let deps := references items name full
    for ref in need do
      unless deps.contains ref do throwError "{name} has lost the reference to {ref}"
    for ref in ban do
      if deps.contains ref then throwError "{name} refers to {ref}"
    IO.println s!"PATH {name} {deps.toList.length}"
  let normalizer := [`QIso.Supplement.Matrix.Frame.force_section,
    `QIso.Supplement.Matrix.Frame.Projection.large_simple,
    `QIso.Supplement.LargeSection.cheap, `QIso.Supplement.Implementer.restriction,
    `QIso.Supplement.Implementer.separate, `QIso.Supplement.Implementer.before_classification,
    `QIso.Supplement.Implementer.classified, `QIso.Supplement.Deletion.Model.cyclic,
    `QIso.Supplement.Implementer.transported_scalar, `QIso.Supplement.Implementer.same_values,
    `QIso.Supplement.Isometry.universal_support, `QIso.Supplement.Isometry.derived_count,
    `QIso.Supplement.Isometry.support_bound, `QIso.Factors.PairGeneration,
    `QIso.Supplement.SmallBaseInput]
  let retired := [`QIso.Supplement.OuterIndexInput, `QIso.Supplement.OuterIndexInput.order,
    `QIso.Supplement.Matrix.Frame.Projection.simple_cost]
  inspect `QIso.Supplement.small_index true normalizer (retired ++ [
    `QIso.Supplement.RowIdentification, `QIso.Supplement.MatrixAutomorphismInput,
    `QIso.Factors.PrimitiveSize, `QIso.Factors.Schreier])
  let recognition := [`QIso.Supplement.Recognition.identify,
    `QIso.Supplement.Recognition.common_quotient, `QIso.Supplement.Recognition.Local.lift,
    `QIso.Supplement.Recognition.ordinary_minimal, `QIso.Supplement.Recognition.graph_large,
    `QIso.Supplement.Recognition.dual_preserves, `QIso.Supplement.Recognition.exact_part,
    `QIso.Supplement.Recognition.polar_minimal, `QIso.Supplement.Recognition.symmetry_bound,
    `QIso.Supplement.Recognition.derived_root, `QIso.Supplement.Recognition.flag_p,
    `QIso.Supplement.Recognition.pair_count, `QIso.Supplement.Recognition.triple_count,
    `QIso.Supplement.Recognition.ordinary_ne_polar,
    `QIso.Supplement.Recognition.orth_forward, `QIso.Supplement.Recognition.between_iff,
    `QIso.Supplement.Recognition.Collineation.field, `QIso.Supplement.Recognition.unit_count,
    `QIso.Supplement.Recognition.Collineation.dim, `QIso.Supplement.Recognition.Collineation.half,
    `QIso.Supplement.Recognition.marked_half, `QIso.Supplement.Recognition.unitary_width,
    `QIso.Supplement.Recognition.alternating_width, `QIso.Supplement.Recognition.Collineation.family_eq]
  let external := [`QIso.Supplement.SmallBaseInput,
    `QIso.Factors.PrimitiveSize, `QIso.Factors.PairGeneration, `QIso.Factors.Schreier]
  inspect `QIso.Supplement.recognize_rows true recognition (retired ++ external ++
    [`QIso.Supplement.MatrixAutomorphismInput])
  inspect `QIso.Supplement.Recognition.identify true [`QIso.Supplement.Recognition.common_quotient]
    (external ++ [`QIso.Supplement.SimpleImage, `QIso.Supplement.RowIdentification])
  let realization := [`QIso.Supplement.Realization.linear_case,
    `QIso.Supplement.Realization.ordinary_joins, `QIso.Supplement.Realization.polar_case,
    `QIso.Supplement.Realization.transpose_generator, `QIso.Supplement.Realization.dual_generated,
    `QIso.Supplement.Realization.Lift.triangle, `QIso.Supplement.Realization.compare_choices,
    `QIso.Supplement.Realization.compatible_sum, `QIso.Supplement.Realization.Lifted.on_line,
    `QIso.Supplement.Realization.Lifted.field, `QIso.Supplement.Realization.level_connected,
    `QIso.Supplement.Realization.pairing_rule, `QIso.Supplement.Realization.extend_lift,
    `QIso.Supplement.Realization.Implements.induces]
  inspect `QIso.Supplement.Realization.generators true realization
    (external ++ [`QIso.Supplement.MatrixAutomorphismInput, `QIso.Supplement.SimpleImage])
  let projective := recognition ++ realization ++ [`QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms, `QIso.Supplement.Realization.generators,
    `QIso.Supplement.projective_of_rows, `QIso.Supplement.automorphisms_of_generators]
  inspect `QIso.Supplement.projective_law true projective (retired ++ external)
  let route := [`QIso.SourcePlan.plan, `QIso.Rebuilt.program, `QIso.FibreWindow.run]
  let colors := [`QIso.Supplement.Colors.rank, `QIso.Supplement.Colors.filterLeaf,
    `QIso.Supplement.Colors.access, `QIso.WideBoard.prepared]
  let outputs := [`QIso.Supplement.Colors.answer, `QIso.Supplement.Colors.total,
    `QIso.Sims.Cache.finish, `QIso.Records.join]
  let reader := [`QIso.Supplement.Trace.replay, `QIso.Supplement.Trace.terminal,
    `QIso.Supplement.Trace.token, `QIso.Supplement.Trace.sequence]
  let forbidden := [`QIso.Supplement.Trace.code, `QIso.Supplement.Trace.recordOf,
    `QIso.Supplement.Trace.latinCode, `QIso.Rebuilt.answer, `QIso.Supplement.Colors.answer,
    `QIso.Supplement.Colors.Tagged.answer]
  inspect `QIso.Supplement.Inputs.certified true (route ++ [
    `QIso.Supplement.Inputs.colored, `QIso.Supplement.Inputs.representations,
    `QIso.Supplement.small_index, `QIso.Supplement.primitive_of_classification,
    `QIso.Supplement.projective_law, `QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms,
    `QIso.Supplement.Colors.ordinary_correct, `QIso.Supplement.Colors.latin_correct,
    `QIso.Supplement.Trace.replay_reads, `QIso.Supplement.Trace.all_close,
    `QIso.Supplement.Trace.length_formula, `QIso.Supplement.Trace.menu_iff]) []
  inspect `QIso.Supplement.Inputs.allOrders true (route ++ [
    `QIso.Supplement.Inputs.representations, `QIso.Supplement.AllOrders.Cut.correct,
    `QIso.Supplement.AllOrders.Direct.correct, `QIso.Supplement.AllOrders.Direct.rejection,
    `QIso.Supplement.AllOrders.Direct.sift_bound, `QIso.Supplement.Trace.all_close,
    `QIso.Supplement.Trace.length_formula, `QIso.Supplement.Trace.menu_iff,
    `QIso.Supplement.Cayley.transported, `QIso.Supplement.Cayley.uncolored,
    `QIso.Supplement.Colors.Tagged.aggregate_bound, `QIso.Supplement.Colors.total_bound]) []
  inspect `QIso.Supplement.Colors.ordinary false (route ++ colors ++ outputs) []
  inspect `QIso.Supplement.Colors.latin false (route ++ colors ++ outputs ++ [
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Supplement.Colors.Tagged.aggregate]) []
  inspect `QIso.Supplement.Trace.plain false (route ++ reader) forbidden
  inspect `QIso.Supplement.Trace.plainLatin false (route ++ reader) forbidden
  inspect `QIso.Supplement.Trace.ordinaryReader false (route ++ reader ++ colors) forbidden
  inspect `QIso.Supplement.Trace.taggedReader false (route ++ reader ++ colors) forbidden
  inspect `QIso.Supplement.Inputs.withVerificationCounts true [
    `QIso.Supplement.Inputs.allOrders, `QIso.Supplement.Verification.orderCut_eq,
    `QIso.Supplement.Verification.tracks_walk, `QIso.Supplement.Verification.tracks_scan,
    `QIso.Supplement.Verification.direct_count, `QIso.Supplement.Verification.ledger,
    `QIso.Supplement.Verification.plain_weighted, `QIso.Supplement.Verification.color_weighted,
    `QIso.Supplement.Verification.colored_latin_bound] []
  let active := [`QIso.SourcePlan.plan, `QIso.FibreWindow.run, `QIso.Rebuilt.instrument,
    `QIso.Supplement.AllOrders.Direct.attempt, `QIso.Supplement.Verification.Read.select,
    `QIso.Supplement.Verification.walk, `QIso.Supplement.Verification.scan,
    `QIso.Supplement.Verification.price]
  let hidden := forbidden ++ [`QIso.Supplement.AllOrders.Direct.data,
    `QIso.Supplement.AllOrders.Direct.answer, `QIso.Supplement.Verification.charge,
    `QIso.Stack.visits, `QIso.Rebuilt.search, `QIso.Rebuilt.receipts]
  inspect `QIso.Supplement.Verification.Read.table false active hidden
  inspect `QIso.Supplement.Verification.Read.square false active hidden
  inspect `QIso.Supplement.Verification.Read.coloredTable false (active ++ colors) hidden
  inspect `QIso.Supplement.Verification.Read.coloredSquare false (active ++ colors) hidden
  let arrays := [`QIso.Supplement.Grids.run, `QIso.Supplement.Grids.pair,
    `QIso.Supplement.Grids.validate, `QIso.Supplement.Grids.shape, `QIso.Supplement.Grids.line,
    `QIso.Supplement.Grids.mark, `QIso.Input.make, `QIso.Input.entry]
  inspect `QIso.Supplement.Grids.search false arrays [`QIso.Input.decode]
  inspect `QIso.Supplement.Grids.inspect false (arrays ++ [`QIso.Supplement.Verification.finish])
    (hidden ++ [`QIso.Input.decode, `QIso.Supplement.Grids.search])
  inspect `QIso.Supplement.Inputs.grids true (arrays ++ [
    `QIso.Supplement.Inputs.withVerificationCounts, `QIso.Supplement.Grids.mark_spec,
    `QIso.Supplement.Grids.validate_spec, `QIso.Supplement.Grids.agreement,
    `QIso.Supplement.Grids.inspect_bound, `QIso.Supplement.Grids.grids_le]) []
  inspect `QIso.Supplement.Inputs.range true (route ++ [
    `QIso.Supplement.Inputs.representations, `QIso.Supplement.Paper.range_iff,
    `QIso.Supplement.Paper.local_coefficient, `QIso.Supplement.Paper.shift,
    `QIso.Supplement.Paper.coefficient, `QIso.Rebuilt.eventually_checked,
    `QIso.Supplement.Colors.all, `QIso.Supplement.Trace.all]) []
  let compiled := [`QIso.Supplement.Ranking.Comparison.first,
    `QIso.Supplement.Ranking.Comparison.slot, `QIso.Supplement.Ranking.Comparison.build,
    `QIso.Supplement.Ranking.components, `QIso.Supplement.Ranking.fields,
    `QIso.Supplement.Grids.Test.scan, `QIso.Supplement.Colors.pack]
  let omitRanks := [`QIso.Supplement.Colors.rank, `QIso.Supplement.Ranking.join,
    `QIso.Supplement.Ranking.Comparison.classicalTest]
  inspect `QIso.Supplement.Ranking.join false compiled
    [`QIso.Supplement.Colors.rank, `QIso.Supplement.Ranking.Comparison.classicalTest]
  let labels := [`QIso.Supplement.Ranking.lookup, `QIso.Supplement.Ranking.work,
    `QIso.Supplement.Ranking.source, `QIso.Supplement.Ranking.target]
  inspect `QIso.Supplement.Ranking.start false (arrays ++ labels) omitRanks
  inspect `QIso.Supplement.Ranking.read false (arrays ++ labels)
    (hidden ++ omitRanks ++ [`QIso.Supplement.Ranking.start])
  let filtered := [`QIso.Supplement.Colors.filterLeaf, `QIso.Supplement.Colors.access,
    `QIso.WideBoard.prepared]
  inspect `QIso.Supplement.Ranking.solveTable false (route ++ filtered ++ outputs) omitRanks
  inspect `QIso.Supplement.Ranking.solveSquare false (route ++ filtered ++ outputs ++ [
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Supplement.Colors.Tagged.aggregate]) omitRanks
  inspect `QIso.Supplement.Ranking.readTable false (active ++ filtered) (hidden ++ omitRanks)
  inspect `QIso.Supplement.Ranking.readSquare false (active ++ filtered) (hidden ++ omitRanks)
  inspect `QIso.Supplement.Inputs.finiteColors true (normalizer ++ projective ++ compiled ++ arrays ++
    labels ++ [
    `QIso.Supplement.small_index, `QIso.Supplement.primitive_of_classification,
    `QIso.Supplement.projective_law, `QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms,
    `QIso.Supplement.Inputs.grids, `QIso.Supplement.Paper.bound_eq,
    `QIso.Supplement.Ranking.store, `QIso.Supplement.Ranking.serve,
    `QIso.Supplement.Ranking.join_bound, `QIso.Supplement.Ranking.polynomial,
    `QIso.Supplement.Ranking.Comparison.same_first]) retired
  IO.println "PATHS PASS normalizer, recognition and realization proofs, six search results, readers, array checks and stored color ranks"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let fields := getStructureFields env `QIso.Supplement.Inputs
  unless fields == #[`permutation, `pair, `schreier, `smallBase] do
    throwError "Unexpected Inputs fields {fields}"
  IO.println "INPUTS PASS permutation pair schreier smallBase"
  let mut items : Std.HashMap Name ConstantInfo := {}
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
      items := items.insert c.name c
      all := all.push c.name
  if frozen != 4754 || modules ≤ frozen then throwError "Incomplete inventory"
  paths items
  let task : CollectAxioms.M Unit := all.forM CollectAxioms.collect
  let (_, audit) := (task.run env).run {}
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless permitted.contains ax do throwError "Disallowed axiom {ax}"
  IO.println s!"AXIOMS PASS {modules} modules, {all.size} declarations including generated names"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"

#print axioms QIso.Supplement.Implementer.realized_bound
#print axioms QIso.Supplement.Isometry.derived_bound
#print axioms QIso.Supplement.small_index
#print axioms QIso.Supplement.primitive_of_classification
#print axioms QIso.Supplement.automorphisms_of_generators
#print axioms QIso.Supplement.Recognition.identify
#print axioms QIso.Supplement.recognize_rows
#print axioms QIso.Supplement.Realization.generators
#print axioms QIso.Supplement.matrix_automorphisms
#print axioms QIso.Supplement.projective_law
#print axioms QIso.Supplement.projective_of_rows
#print axioms QIso.Supplement.Inputs.representations
#print axioms QIso.Supplement.Inputs.concrete
#print axioms QIso.Supplement.Inputs.colored
#print axioms QIso.Supplement.Inputs.certified
#print axioms QIso.Supplement.Inputs.groups
#print axioms QIso.Supplement.Inputs.allOrders
#print axioms QIso.Supplement.Inputs.withVerificationCounts
#print axioms QIso.Supplement.Inputs.grids
#print axioms QIso.Supplement.Inputs.range
#print axioms QIso.Supplement.Inputs.finiteColors
