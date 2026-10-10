import RequestProject.Parshin.PicardNodeWeierstrass.IntegralTraceNormProducer
import RequestProject.Parshin.PicardNodeWeierstrass.IntegralCoordinatesProducer
import RequestProject.Parshin.PicardNodeWeierstrass.PicardQuadraticField
import RequestProject.Parshin.PicardNodeWeierstrass.IntegralClosedDescent
import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticNormality
import RequestProject.Parshin.PicardNodeWeierstrass.Normality

open Lean Elab Command
set_option maxHeartbeats 0

/-! Recursive kernel/axiom gate for the genuine quadratic integrality producer.
Every declaration must be checked; any unapproved axiom rejects the build. -/
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PICARD_QUADRATIC_PRODUCER_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Parshin.PicardNodeWeierstrass.IntegralTraceNormProducer,
    `RequestProject.Parshin.PicardNodeWeierstrass.IntegralCoordinatesProducer,
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionEmbedding,
    `RequestProject.Parshin.PicardNodeWeierstrass.PicardQuadraticField,
    `RequestProject.Parshin.PicardNodeWeierstrass.IntegralClosedDescent,
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticNormality,
    `RequestProject.Parshin.PicardNodeWeierstrass.QuadraticAdjoinEquiv,
    `RequestProject.Parshin.PicardNodeWeierstrass.Normality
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
            throwError m!"PICARD_QUADRATIC_PRODUCER_UNCHECKED {name}"
          counts := counts.set! i (counts[i]!+1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"PICARD_QUADRATIC_PRODUCER_EMPTY {modules[i]!}"
    logInfo m!"PICARD_QUADRATIC_PRODUCER_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_,state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PICARD_QUADRATIC_PRODUCER_UNVISITED {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PICARD_QUADRATIC_PRODUCER_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PICARD_QUADRATIC_PRODUCER_AXIOMS {state.axioms.toList}"
  logInfo m!"PICARD_QUADRATIC_PRODUCER_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PICARD_QUADRATIC_PRODUCER_KERNEL_PASSED"
