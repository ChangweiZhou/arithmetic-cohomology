import RequestProject.DRR.PairingMaps

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive public/private/generated declaration and transitive-axiom
audit of the seven pairing implementation modules. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_PAIRING_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.DRR.PairingMaps.Evaluation,
    `RequestProject.DRR.PairingMaps.Naturality,
    `RequestProject.DRR.PairingMaps.Normalization,
    `RequestProject.DRR.PairingMaps.ExactModels,
    `RequestProject.DRR.PairingMaps.BaseChange,
    `RequestProject.DRR.PairingMaps.InsertionCoherence,
    `RequestProject.DRR.PairingMaps.UnitComparison
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts := Array.replicate modules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!
      for i in [:modules.size] do
        if moduleName == modules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"DRR_PAIRING_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_PAIRING_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_PAIRING_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_PAIRING_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_PAIRING_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_PAIRING_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_PAIRING_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_PAIRING_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_PAIRING_KERNEL_PASSED"

#check ArithCoh.DRR.PairingMaps.quotientDual_tmul_apply
#check ArithCoh.DRR.PairingMaps.crossEffect
#check ArithCoh.DRR.PairingMaps.crossEffect_naturality
#check ArithCoh.DRR.PairingMaps.crossEffect_scale
#check ArithCoh.DRR.PairingMaps.crossEffect_common_normalization
#check ArithCoh.DRR.PairingMaps.canonicalPairing
#check ArithCoh.DRR.PairingMaps.insertionPairing_section_independent
#check ArithCoh.DRR.PairingMaps.canonicalPairing_eq_insertionPairing
#check ArithCoh.DRR.PairingMaps.dualExtension_tmul_apply
#check ArithCoh.DRR.PairingMaps.dualExtension_one_tmul
#check ArithCoh.DRR.PairingMaps.quotientDual_baseChange
#check ArithCoh.DRR.PairingMaps.quotient_baseChange
#check ArithCoh.DRR.PairingMaps.crossEffectExtension
#check ArithCoh.DRR.PairingMaps.crossEffect_baseChange
#check ArithCoh.DRR.PairingMaps.quotient_compose
#check ArithCoh.DRR.PairingMaps.quotientDual_compose
#check ArithCoh.DRR.PairingMaps.composeInsertion_assoc
#check ArithCoh.DRR.PairingMaps.crossEffect_compose
#check ArithCoh.DRR.PairingMaps.existsUnique_comparisonUnit
#check ArithCoh.DRR.PairingMaps.comparisonUnit_cocycle
#check ArithCoh.DRR.PairingMaps.comparisonUnit_baseChange
#check ArithCoh.DRR.PairingMaps.crossEffect_comparisonUnit
#check ArithCoh.DRR.PairingMaps.crossEffect_equal_of_comparisonUnit_eq
#check ArithCoh.DRR.PairingMaps.crossEffect_eq_iff_comparisonUnit_eq
