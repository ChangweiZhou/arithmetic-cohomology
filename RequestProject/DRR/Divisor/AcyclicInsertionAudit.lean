import RequestProject.DRR.Divisor.AcyclicInsertionMaps
import RequestProject.DRR.Divisor.CurveAcyclicInsertionMaps

open Lean Elab Command
set_option maxHeartbeats 0

/-! Audit every public/private/generated declaration of the geometric acyclic
insertion module. This certifies its actual H0 determinant-map construction
and explicit vanishing scope, not global Mumford normalization or S6 comparison. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_ACYCLIC_INSERTION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.DRR.Divisor.AcyclicInsertionMaps,
    `RequestProject.DRR.Divisor.CurveAcyclicInsertionMaps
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
            throwError m!"DRR_ACYCLIC_INSERTION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_ACYCLIC_INSERTION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_ACYCLIC_INSERTION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_ACYCLIC_INSERTION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_ACYCLIC_INSERTION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_ACYCLIC_INSERTION_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_ACYCLIC_INSERTION_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_ACYCLIC_INSERTION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_ACYCLIC_INSERTION_KERNEL_PASSED"

#check ArithCoh.DRR.Divisor.acyclicInsertionRow
#check ArithCoh.DRR.Divisor.acyclicInsertionH1_subsingleton
#check ArithCoh.DRR.Divisor.acyclicInsertionQuotient_projective
#check ArithCoh.DRR.Divisor.acyclicInsertionDeterminant
#check ArithCoh.DRR.Divisor.acyclicInsertionDeterminant_eq_of_section
#check ArithCoh.DRR.Divisor.curveAcyclicQuotient_projective
#check ArithCoh.DRR.Divisor.curveAcyclicInsertionDeterminant
#check ArithCoh.DRR.Divisor.curveAcyclicInsertionDeterminant_eq_of_section
