import FaltingsRRActualCompatibleExtensionRows
import FaltingsRRActualCompatibleExtensionContraction
import FaltingsRRActualCompatibleExtensionOrders
import FaltingsRRActualCompatibleExtensionFrameScalars
import FaltingsRRActualCompatibleExtensionCohomology
import FaltingsRRActualConeTopCohomology
import FaltingsRRActualIntegralPointCohomology
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualCompatibleExtensionRows"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.sourceRow,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.targetRow,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleDifferential,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.leftH1,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleH1,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.f,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.q,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.delta,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.h,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.h_mk,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.f_injective,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.f_q_exact,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.q_delta_exact,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.delta_h_exact,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.h_surjective,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.firstRow,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleRow,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.lastRow,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.U,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.J,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.insertion,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.boundaryMap,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.boundaryMap_bijective,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.boundaryEquiv,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleBoundarySection,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleCokernelSection] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualCompatibleExtensionRows"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualCompatibleExtensionContraction"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.sourceBasis,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.targetBasis,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.contraction,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.contraction_sections,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.contraction_sections_coordinate] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualCompatibleExtensionContraction"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualCompatibleExtensionOrders"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.exchangeMiddle,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.exchangeMiddle_apply,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.exchangeMiddle_determinant,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.rotateFirst,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.rotateFirst_apply,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.rotateFirst_determinant,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.quotientBasis,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.leftCokernelBasis,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleKernelBasis,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleBoundaryBasis,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.leftBasis0,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.leftBasis1,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.productBasis0,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleBasis0,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleBasis1,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.sourceLiftCorrection,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.oldSourceCoordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.newSourceCoordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.sourceCoordinates_correction,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.targetLiftCorrection,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.oldTargetCoordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.newTargetCoordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.targetCoordinates_correction] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualCompatibleExtensionOrders"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualCompatibleExtensionFrameScalars"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.productBasis0_coordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleBasis0_coordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.leftBasis1_coordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.middleBasis1_coordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.source_frame_scalar,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.target_frame_scalar,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.compatible_sign] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualCompatibleExtensionFrameScalars"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualCompatibleExtensionCohomology"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.lineDegree,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topCoordinate,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topLineVector,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topLineCoordinate,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topCoordinate_topDetVector,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topLineVector_tmul,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topLineVector_spans,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.topLineVector_change,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.contractionInFrames,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.contractionInFrames_independent,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cohomologyContraction,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cohomologyContraction_sections,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cochainRow,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cochainSection,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.ordinaryCochainInsertion,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cochainInsertion,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cochainInsertion_generator,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.insertion_adapted_generator,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.cohomologyContraction_product_generator,
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleExtension_cohomology] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualCompatibleExtensionCohomology"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualConeTopCohomology"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalLineDegree_naturality,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeTopTransport,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeTopTransport_frames,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeTopTransport_cohomology] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualConeTopCohomology"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualIntegralPointCohomology"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalLinearEquivThreeSquare,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalIntegralCohomologyCoordinate,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalIntegralTransport_topCohomology,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalTwoTermTransport_topCohomology] do
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualIntegralPointCohomology"
  err.flush
