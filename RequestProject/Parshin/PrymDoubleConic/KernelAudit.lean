import RequestProject.Parshin.PrymDoubleConic
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/-! All loaded kernel declarations in the seventeen proof modules, including unused private certificates. -/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DOUBLE_CONIC_AUDIT_REQUIRES_PRIVATE_IMPORT_MODE"
  logInfo "DOUBLE_CONIC_AUDIT_PRIVATE_IMPORT_MODE_PASSED"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymDoubleConic.ActualClosure,
    `RequestProject.Parshin.PrymDoubleConic.AllPlace,
    `RequestProject.Parshin.PrymDoubleConic.ChartPieces,
    `RequestProject.Parshin.PrymDoubleConic.Closing,
    `RequestProject.Parshin.PrymDoubleConic.CompactMetric,
    `RequestProject.Parshin.PrymDoubleConic.Compatibility,
    `RequestProject.Parshin.PrymDoubleConic.FiniteChart,
    `RequestProject.Parshin.PrymDoubleConic.FrameRingLink,
    `RequestProject.Parshin.PrymDoubleConic.Frames,
    `RequestProject.Parshin.PrymDoubleConic.GlobalClosure,
    `RequestProject.Parshin.PrymDoubleConic.GoodPrime,
    `RequestProject.Parshin.PrymDoubleConic.ModularCertificates,
    `RequestProject.Parshin.PrymDoubleConic.Overlap,
    `RequestProject.Parshin.PrymDoubleConic.PolynomialCertificates,
    `RequestProject.Parshin.PrymDoubleConic.PolynomialGrowth,
    `RequestProject.Parshin.PrymDoubleConic.ProducerConsumer,
    `RequestProject.Parshin.PrymDoubleConic.SmoothTail
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selectedModuleIndices : Std.HashMap Name Nat := {}
  for i in [:selectedModules.size] do
    selectedModuleIndices := selectedModuleIndices.insert selectedModules[i]! i
  let mut selected : Array (Name × Name) := #[]
  let mut counts : Array Nat := Array.replicate selectedModules.size 0
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx.toNat]!
      if let some selectedIdx := selectedModuleIndices[modName]? then
        unless (env.checked.get.find? name).isSome do
          throwError m!"DOUBLE_CONIC_AUDIT_MISSING_KERNEL_DECLARATION {name}"
        selected := selected.push (modName, name)
        counts := counts.set! selectedIdx (counts[selectedIdx]! + 1)
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"DOUBLE_CONIC_AUDIT_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"DOUBLE_CONIC_AUDIT_MODULE {selectedModules[i]!} {counts[i]!}"
  -- Traverse all declaration closures with a shared visited set, including generated constants.
  -- A single aggregate closure proves that every selected declaration uses only allowed axioms.
  let traverse : Lean.CollectAxioms.M Unit := do
    for (_, name) in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for (_, name) in selected do
    unless state.visited.contains name do
      throwError m!"DOUBLE_CONIC_AUDIT_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DOUBLE_CONIC_AUDIT_UNEXPECTED_AXIOMS {unexpected.toList}"
  for (modName, name) in selected do
    logInfo m!"DOUBLE_CONIC_AUDIT_DECLARATION {modName} {name}"
  logInfo m!"DOUBLE_CONIC_AUDIT_AGGREGATE_AXIOMS {state.axioms.toList}"
  logInfo m!"DOUBLE_CONIC_AUDIT_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"DOUBLE_CONIC_AUDIT_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DOUBLE_CONIC_AUDIT_PASSED"
