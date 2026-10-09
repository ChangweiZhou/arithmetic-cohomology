import RequestProject.DRR.Noether.CoprimeComparison
open Lean Elab Command
set_option maxHeartbeats 0

#check @ArithCoh.Mumford.coprimeScalar_lattice
#check @ArithCoh.Mumford.coprimeLatticeEquiv_apply
#check @ArithCoh.Mumford.coprimeScalar_powers
#check @ArithCoh.Mumford.coprime_commonRoot_unique
#check @ArithCoh.DRR.Noether.infiniteDefect_coprimeScalar
#check @ArithCoh.DRR.Noether.noether_degree_of_coprime_integral_comparisons
#check @ArithCoh.DRR.Noether.noether_degree_of_coprime_integral_isometries
#check @ArithCoh.DRR.Noether.noether_degree_of_powered_integral_comparison
#check @ArithCoh.DRR.Noether.noether_degree_of_powered_integral_norm
#check @ArithCoh.DRR.Noether.noether_degree_of_powered_integral_isometry

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_MUMFORD_BRIDGE_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.CoprimeComparison,
    `RequestProject.DRR.Noether.PoweredComparison,
    `RequestProject.DRR.Noether.CoprimeComparison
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
            throwError m!"DRR_MUMFORD_BRIDGE_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_MUMFORD_BRIDGE_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_MUMFORD_BRIDGE_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_MUMFORD_BRIDGE_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_MUMFORD_BRIDGE_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_MUMFORD_BRIDGE_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_MUMFORD_BRIDGE_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_MUMFORD_BRIDGE_KERNEL_PASSED"
