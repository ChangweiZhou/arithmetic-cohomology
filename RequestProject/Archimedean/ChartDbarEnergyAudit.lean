import RequestProject.Archimedean.ChartDbarAdjoint
import RequestProject.Archimedean.ChartDbarTranslation
import RequestProject.Archimedean.Imported.EllipticPDE.LpExtendByZero

open Lean Elab Command
set_option maxHeartbeats 0

/-! Exhaustive kernel and axiom audit of the local dbar energy/adjoint/translation
producers and the selected licensed Lp ports. No global Hodge/Quillen endpoint
or full repository build is asserted. -/

#check @ArithCoh.Archimedean.test_localDbar_energy
#check @ArithCoh.Archimedean.chartDbar_formalAdjoint
#check @ArithCoh.Archimedean.chartDpartial_dbar
#check @ArithCoh.Archimedean.test_translation_le_dbar_energy
#check @MeasureTheory.lpExtendByZero

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_CHART_ENERGY_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Archimedean.ChartDbarEnergy,
    `RequestProject.Archimedean.ChartDbarAdjoint,
    `RequestProject.Archimedean.ChartDbarTranslation,
    `RequestProject.Archimedean.Imported.EllipticPDE.LpExtendByZero,
    `RequestProject.Archimedean.Imported.EllipticPDE.PoincareInequality,
    `RequestProject.Archimedean.Imported.EllipticPDE.LpTranslation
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
            throwError m!"DRR_CHART_ENERGY_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_CHART_ENERGY_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_CHART_ENERGY_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_CHART_ENERGY_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_CHART_ENERGY_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_CHART_ENERGY_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_CHART_ENERGY_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_CHART_ENERGY_KERNEL_PASSED"
