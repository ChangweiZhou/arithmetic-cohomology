import RequestProject.Mumford.FiniteExteriorBaseChange
import RequestProject.Mumford.FiniteNormBaseChange
import RequestProject.Mumford.LocalDeterminantCoordinates
import RequestProject.Mumford.FiniteExteriorDeterminantLattice
import RequestProject.Mumford.LocalFiniteNormDeterminantLattice

open Lean Elab Command

#print axioms ArithCoh.Mumford.FiniteNormSquare.finiteExteriorBaseChange
#print axioms ArithCoh.Mumford.FiniteNormSquare.finiteExteriorBaseChange_tmul_wedge
#print axioms ArithCoh.Mumford.FiniteNormSquare.finiteExteriorBaseChange_basis_independent
#print axioms ArithCoh.Mumford.FiniteNormSquare.norm_scalarExtension
#print axioms ArithCoh.Mumford.detIdeal_scalarExtension
#print axioms ArithCoh.Mumford.detIdeal_span_rankTuple
#print axioms ArithCoh.Mumford.detIdeal_canLattice_integralBasis
#print axioms ArithCoh.Mumford.detIdeal_canLattice_baseChangeBasis
#print axioms ArithCoh.Mumford.finiteExteriorDeterminantLattice
#print axioms ArithCoh.Mumford.finiteExteriorDeterminantLattice_wedge
#print axioms ArithCoh.Mumford.finiteExteriorDeterminantLattice_basis_independent
#print axioms ArithCoh.Mumford.localFiniteNormLatticeWithBases_independent
#print axioms ArithCoh.Mumford.localFiniteNormDeterminantLattice
#print axioms ArithCoh.Mumford.localFiniteNormDeterminantLattice_basis_independent
#print axioms ArithCoh.Mumford.localFiniteFlatNormDeterminantLattice

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "MUMFORD_NORM_SCALAR_EXTENSION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.Mumford.FiniteExteriorBaseChange,
    `RequestProject.Mumford.FiniteNormBaseChange,
    `RequestProject.Mumford.DeterminantIdealScalarExtension,
    `RequestProject.Mumford.LocalDeterminantCoordinates,
    `RequestProject.Mumford.FiniteExteriorDeterminantLattice,
    `RequestProject.Mumford.LocalFiniteNormDeterminantLattice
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
            throwError m!"MUMFORD_NORM_SCALAR_EXTENSION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"MUMFORD_NORM_SCALAR_EXTENSION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"MUMFORD_NORM_SCALAR_EXTENSION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"MUMFORD_NORM_SCALAR_EXTENSION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"MUMFORD_NORM_SCALAR_EXTENSION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"MUMFORD_NORM_SCALAR_EXTENSION_AXIOMS {state.axioms.toList}"
  logInfo m!"MUMFORD_NORM_SCALAR_EXTENSION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "MUMFORD_NORM_SCALAR_EXTENSION_KERNEL_PASSED"
