import RequestProject.Parshin.FermatTameNormalization

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and transitive dependency audit for every declaration
in this iteration. Standard arithmetic/geometric inputs and the conjectural field-Vojta
input remain explicit. This audit proves none of those inputs. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "FERMAT_TAME_NORMALIZATION_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.FermatTameNormalization.ActualIntrinsicTrace,
    `RequestProject.Parshin.FermatTameNormalization.Arithmetic,
    `RequestProject.Parshin.FermatTameNormalization.Balance,
    `RequestProject.Parshin.FermatTameNormalization.ContactShift,
    `RequestProject.Parshin.FermatTameNormalization.DegreeBound,
    `RequestProject.Parshin.FermatTameNormalization.Etale,
    `RequestProject.Parshin.FermatTameNormalization.IntegralClosure,
    `RequestProject.Parshin.FermatTameNormalization.IntegralCriterion,
    `RequestProject.Parshin.FermatTameNormalization.KummerAlgebra,
    `RequestProject.Parshin.FermatTameNormalization.Lattice,
    `RequestProject.Parshin.FermatTameNormalization.Multiplication,
    `RequestProject.Parshin.FermatTameNormalization.Normalization,
    `RequestProject.Parshin.FermatTameNormalization.OrderIndex,
    `RequestProject.Parshin.FermatTameNormalization.Projectors,
    `RequestProject.Parshin.FermatTameNormalization.RamificationBridge,
    `RequestProject.Parshin.FermatTameNormalization.RawDiscriminant,
    `RequestProject.Parshin.FermatTameNormalization.SharpClosure,
    `RequestProject.Parshin.FermatTameNormalization.SharperDescent,
    `RequestProject.Parshin.FermatTameNormalization.TameCounting,
    `RequestProject.Parshin.FermatTameNormalization.Trace,
    `RequestProject.Parshin.FermatTameNormalization.TraceMatrix
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array Nat := Array.replicate selectedModules.size 0
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx.toNat]!
      for i in [:selectedModules.size] do
        if modName == selectedModules[i]! then
          unless (env.checked.get.find? name).isSome do
            throwError m!"FERMAT_TAME_NORMALIZATION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"FERMAT_TAME_NORMALIZATION_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"FERMAT_TAME_NORMALIZATION_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"FERMAT_TAME_NORMALIZATION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"FERMAT_TAME_NORMALIZATION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"FERMAT_TAME_NORMALIZATION_AXIOMS {state.axioms.toList}"
  logInfo m!"FERMAT_TAME_NORMALIZATION_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"FERMAT_TAME_NORMALIZATION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "FERMAT_TAME_NORMALIZATION_KERNEL_PASSED"
