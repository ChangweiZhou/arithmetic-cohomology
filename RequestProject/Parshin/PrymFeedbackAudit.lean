import RequestProject.Parshin.PrymDoubleConicPell
import RequestProject.Parshin.PrymCoverDiagnostics

open Lean Elab Command
set_option maxHeartbeats 0

/-! All declarations, including private/generated ones, in the thirteen
new implementation modules must have been checked by the kernel. The
audit also traverses every transitive axiom dependency. It does not
remove explicit geometric or analytic hypotheses from theorem types. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_FEEDBACK_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymDoubleConicPell.Cofactor,
    `RequestProject.Parshin.PrymDoubleConicPell.Pell,
    `RequestProject.Parshin.PrymDoubleConicPell.Boundary,
    `RequestProject.Parshin.PrymDoubleConicPell.Noether,
    `RequestProject.Parshin.PrymDoubleConicPell.Normalization,
    `RequestProject.Parshin.PrymDoubleConicPell.SmoothPath,
    `RequestProject.Parshin.PrymDoubleConicPell.ConditionalClosure,
    `RequestProject.Parshin.PrymCoverDiagnostics.TripodNetwork,
    `RequestProject.Parshin.PrymCoverDiagnostics.DirichletBlocks,
    `RequestProject.Parshin.PrymCoverDiagnostics.TripodCertificate,
    `RequestProject.Parshin.PrymCoverDiagnostics.ClosedFormula,
    `RequestProject.Parshin.PrymCoverDiagnostics.ChainCertificate,
    `RequestProject.Parshin.PrymCoverDiagnostics.DoubleCoverDiagnostic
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
            throwError m!"PRYM_FEEDBACK_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_FEEDBACK_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_FEEDBACK_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_FEEDBACK_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_FEEDBACK_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_FEEDBACK_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_FEEDBACK_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_FEEDBACK_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_FEEDBACK_KERNEL_PASSED"

#check ArithCoh.Parshin.PrymDoubleConicPell.boundary_log_error
#check ArithCoh.Parshin.PrymDoubleConicPell.Normalization.not_isSquare_ratFunc_of_simple_root
#check ArithCoh.Parshin.PrymDoubleConicPell.Normalization.quadraticPolynomial_irreducible
#check ArithCoh.Parshin.PrymDoubleConicPell.conditional_pell_closure
#check ArithCoh.Parshin.PrymCoverDiagnostics.tripod_closed_defect_upper
#check ArithCoh.Parshin.PrymCoverDiagnostics.double_cover_closed_defect_pos
