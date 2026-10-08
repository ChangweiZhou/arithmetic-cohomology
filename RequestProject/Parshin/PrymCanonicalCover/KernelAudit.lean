import RequestProject.Parshin.PrymCanonicalCover

open Lean Elab Command
set_option maxHeartbeats 0

/-! All declarations, including private/generated ones, in the seven
new implementation modules must have been checked by the kernel. The
audit also traverses every transitive axiom dependency. It does not
remove explicit geometric or analytic hypotheses from theorem types. -/

run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "PRYM_CANONICAL_COVER_REQUIRES_PRIVATE_IMPORT_MODE"
  let selectedModules : Array Name := #[
    `RequestProject.Parshin.PrymCanonicalCover.Quadratic,
    `RequestProject.Parshin.PrymCanonicalCover.FrameChange,
    `RequestProject.Parshin.PrymCanonicalCover.Coordinates,
    `RequestProject.Parshin.PrymCanonicalCover.Sections,
    `RequestProject.Parshin.PrymCanonicalCover.DegreeTwo,
    `RequestProject.Parshin.PrymCanonicalCover.Infinity,
    `RequestProject.Parshin.PrymCanonicalCover.Uniformity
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
            throwError m!"PRYM_CANONICAL_COVER_UNCHECKED_DECLARATION {name}"
          counts := counts.set! i (counts[i]! + 1)
          selected := selected.push name
  for i in [:selectedModules.size] do
    if counts[i]! == 0 then
      throwError m!"PRYM_CANONICAL_COVER_EMPTY_MODULE {selectedModules[i]!}"
    logInfo m!"PRYM_CANONICAL_COVER_MODULE {selectedModules[i]!} {counts[i]!}"
  let traverse : Lean.CollectAxioms.M Unit := do
    for name in selected do
      Lean.CollectAxioms.collect name
  let (_, state) := (traverse.run env).run {}
  for name in selected do
    unless state.visited.contains name do
      throwError m!"PRYM_CANONICAL_COVER_UNVISITED_DECLARATION {name}"
  let unexpected := state.axioms.filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError m!"PRYM_CANONICAL_COVER_UNEXPECTED_AXIOMS {unexpected.toList}"
  logInfo m!"PRYM_CANONICAL_COVER_AXIOMS {state.axioms.toList}"
  logInfo m!"PRYM_CANONICAL_COVER_TOTAL_MODULES {selectedModules.size}"
  logInfo m!"PRYM_CANONICAL_COVER_TOTAL_DECLARATIONS {selected.size}"
  logInfo "PRYM_CANONICAL_COVER_KERNEL_PASSED"

#check ArithCoh.Parshin.PrymCanonicalCover.coverPresentationEquiv
#check ArithCoh.Parshin.PrymCanonicalCover.doubleCoverEquivAdjoinRoot
#check ArithCoh.Parshin.PrymCanonicalCover.unitFrameChange_cocycle
#check ArithCoh.Parshin.PrymCanonicalCover.unitFrameChange_basis_det
#check ArithCoh.Parshin.PrymCanonicalCover.coverSection_finrank
#check ArithCoh.Parshin.PrymCanonicalCover.coverDegreeTwo_range_eq
#check ArithCoh.Parshin.PrymCanonicalCover.coverDegreeTwo_finrank
#check ArithCoh.Parshin.PrymCanonicalCover.coverSection_product_blocks
#check ArithCoh.Parshin.PrymCanonicalCover.invariantProductMap_factorization
#check ArithCoh.Parshin.PrymCanonicalCover.invariantProductMap_kernel
#check ArithCoh.Parshin.PrymCanonicalCover.invariantPetri_det
#check ArithCoh.Parshin.PrymCanonicalCover.Infinity.centralProjective_rank_two
#check ArithCoh.Parshin.PrymCanonicalCover.familywise_does_not_imply_uniform
#check ArithCoh.Parshin.PrymCanonicalCover.no_uniform_det_bound_from_surjectivity
#check ArithCoh.Parshin.PrymCanonicalCover.geometricSlope_scaling
