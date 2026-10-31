import RequestProject.DRR.InsertionMaps
import RequestProject.DRR.InsertionMaps.ExactRowSplitCore
import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore
import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore
import RequestProject.DRR.InsertionMaps.TensorCore
import RequestProject.DRR.InsertionMaps.TwoTermCore
import RequestProject.DRR.InsertionMaps.RowFiltrationCore
import RequestProject.DRR.InsertionMaps.RowFiltrationDeterminantCore
import RequestProject.DRR.InsertionMaps.TwoTermFiltrationCore

-- drr-branch merge: five implementation facades now re-export Core modules and hold no
-- declarations, so the Core modules that received their declarations are audited instead.

open Lean Elab Command
set_option maxHeartbeats 0

/-! Audit every public/private/generated declaration of the implementation
modules. This certifies the stated exact-row construction, not the existence
of compatible divisor-insertion models or global Mumford normalization. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "DRR_INSERTION_REQUIRES_PRIVATE_IMPORT_MODE"
  let modules : Array Name := #[
    `RequestProject.DRR.InsertionMaps.ExactRowSplitCore,
    `RequestProject.DRR.InsertionMaps.ExactRowQuotientCore,
    `RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore,
    `RequestProject.DRR.InsertionMaps.TensorCore,
    `RequestProject.DRR.InsertionMaps.TwoTermCore,
    `RequestProject.DRR.InsertionMaps.Naturality,
    `RequestProject.DRR.InsertionMaps.BaseChange,
    `RequestProject.DRR.InsertionMaps.Connecting,
    `RequestProject.DRR.InsertionMaps.RowFiltrationCore,
    `RequestProject.DRR.InsertionMaps.RowFiltrationDeterminantCore,
    `RequestProject.DRR.InsertionMaps.TwoTermFiltrationCore,
    `RequestProject.DRR.InsertionMaps.SubmoduleFiltration,
    `RequestProject.DRR.InsertionMaps.SubcomplexFiltration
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
            throwError m!"DRR_INSERTION_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:modules.size] do
    if counts[i]! == 0 then
      throwError m!"DRR_INSERTION_EMPTY_MODULE {modules[i]!}"
    logInfo m!"DRR_INSERTION_MODULE {modules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"DRR_INSERTION_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"DRR_INSERTION_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"DRR_INSERTION_AXIOMS {state.axioms.toList}"
  logInfo m!"DRR_INSERTION_TOTAL_MODULES {modules.size}"
  logInfo m!"DRR_INSERTION_TOTAL_DECLARATIONS {selected.size}"
  logInfo "DRR_INSERTION_KERNEL_PASSED"

#check ArithCoh.DRR.InsertionMaps.ExactRow.chooseSection
#check ArithCoh.DRR.InsertionMaps.rowDeterminantMap
#check ArithCoh.DRR.InsertionMaps.rowDeterminantMap_section_independent
#check ArithCoh.DRR.InsertionMaps.gradedTensorLambda_assoc
#check ArithCoh.DRR.InsertionMaps.ExactTwoTerm.splitDifferential_apply
#check ArithCoh.DRR.InsertionMaps.ExactTwoTerm.splitToMiddle_isQuasiIso
#check ArithCoh.DRR.InsertionMaps.canonicalInsertionMap
#check ArithCoh.DRR.InsertionMaps.twoTermInsertionMap_section_independent
#check ArithCoh.DRR.InsertionMaps.rowScalar_naturality
#check ArithCoh.DRR.InsertionMaps.rowDeterminantMap_naturality
#check ArithCoh.DRR.InsertionMaps.extensionInsertion_square
#check ArithCoh.DRR.InsertionMaps.ExactTwoTerm.connecting_eq_extension
#check ArithCoh.DRR.InsertionMaps.ExactTwoTerm.extensionMap_class_section_independent
#check ArithCoh.DRR.InsertionMaps.FiltrationSquare.split_square
#check ArithCoh.DRR.InsertionMaps.genericRowSplit_square
#check ArithCoh.DRR.InsertionMaps.rowScalar_filtration
#check ArithCoh.DRR.InsertionMaps.rowDeterminantMap_filtration
#check ArithCoh.DRR.InsertionMaps.insertionScalar_filtration
#check ArithCoh.DRR.InsertionMaps.filtrationSign
#check ArithCoh.DRR.InsertionMaps.twoTermInsertionMap_filtration
#check ArithCoh.DRR.InsertionMaps.canonicalInsertionMap_filtration
#check ArithCoh.DRR.InsertionMaps.submoduleExactRow
#check ArithCoh.DRR.InsertionMaps.SubmoduleFiltration.quotient_exact
#check ArithCoh.DRR.InsertionMaps.SubmoduleFiltration.square
#check ArithCoh.DRR.InsertionMaps.SubcomplexFiltration.innerSequence
#check ArithCoh.DRR.InsertionMaps.SubcomplexFiltration.quotientSequence
#check ArithCoh.DRR.InsertionMaps.SubcomplexFiltration.canonicalInsertion_coherent
