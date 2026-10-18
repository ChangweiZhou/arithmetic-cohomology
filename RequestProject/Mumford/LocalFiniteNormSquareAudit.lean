import RequestProject.Mumford.LocalFiniteNormSquare

open Lean Elab Command

#check @ArithCoh.Mumford.FiniteNormSquare.localFiniteFlatNormSquare
#print axioms ArithCoh.Mumford.FiniteNormSquare.finiteMaximalSpectrum_of_finite_local
#print axioms ArithCoh.Mumford.FiniteNormSquare.invertible_free_of_finite_local
#print axioms ArithCoh.Mumford.FiniteNormSquare.localFiniteNormSquare
#print axioms ArithCoh.Mumford.FiniteNormSquare.localFiniteNormSquare_eq
#print axioms ArithCoh.Mumford.FiniteNormSquare.localFiniteNormSquare_basis_independent
#print axioms ArithCoh.Mumford.FiniteNormSquare.localFiniteNormSquare_natural
#print axioms ArithCoh.Mumford.FiniteNormSquare.localFiniteFlatNormSquare

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "MUMFORD_LOCAL_FINITE_NORM_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.FiniteNormSquare,
    `RequestProject.Mumford.LocalFiniteNormSquare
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
            throwError m!"MUMFORD_LOCAL_FINITE_NORM_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"MUMFORD_LOCAL_FINITE_NORM_EMPTY_MODULE {modules[i]!}"
    logInfo m!"MUMFORD_LOCAL_FINITE_NORM_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"MUMFORD_LOCAL_FINITE_NORM_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"MUMFORD_LOCAL_FINITE_NORM_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"MUMFORD_LOCAL_FINITE_NORM_AXIOMS {state.axioms.toList}"
  logInfo m!"MUMFORD_LOCAL_FINITE_NORM_TOTAL_DECLARATIONS {selected.size}"
  logInfo "MUMFORD_LOCAL_FINITE_NORM_KERNEL_PASSED"
