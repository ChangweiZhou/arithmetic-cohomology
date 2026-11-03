import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionCoordinates
import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticIntegralTraceNorm
import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionCharacteristic

/-! Recursive kernel and axiom audit for the unconditional two-coordinate
fraction representation of quadratic algebras. -/
open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "QUADRATIC_FRACTION_COORDINATES_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionCoordinates,
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticIntegralTraceNorm,
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionCharacteristic
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut selected : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.allImportedModuleNames[idx.toNat]! then
        unless (env.checked.get.find? name).isSome do
          throwError m!"QUADRATIC_FRACTION_COORDINATES_UNCHECKED {name}"
        selected := selected.push name
  if selected.isEmpty then
    throwError "QUADRATIC_FRACTION_COORDINATES_EMPTY_MODULE"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"QUADRATIC_FRACTION_COORDINATES_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"QUADRATIC_FRACTION_COORDINATES_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"QUADRATIC_FRACTION_COORDINATES_DECLARATIONS {selected.size}"
  logInfo m!"QUADRATIC_FRACTION_COORDINATES_AXIOMS {state.axioms.toList}"
  logInfo "QUADRATIC_FRACTION_COORDINATES_KERNEL_PASSED"
