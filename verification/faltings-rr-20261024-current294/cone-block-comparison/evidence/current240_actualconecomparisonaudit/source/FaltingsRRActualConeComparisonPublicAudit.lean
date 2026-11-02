import FaltingsOriginalInsertionContraction
import FaltingsOriginalInsertionLiftContraction
import FaltingsRRActualConeHarmonicSection
import FaltingsRRActualConeCohomology
import FaltingsRRActualConeFrames
import FaltingsRRActualConeFrameCohomology
import FaltingsRRActualIntegralConeExterior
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
  err.putStrLn "OWNER BEGIN FaltingsOriginalInsertionContraction"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionAdaptedBasis0,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionAdaptedBasis1,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_harmonic_adaptedGenerator,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_cohomology_adaptedGenerator,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_cohomology_coordinates] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsOriginalInsertionContraction"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsOriginalInsertionLiftContraction"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionSourceCorrection,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionTargetCorrection,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionLiftedBasis0,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionLiftedBasis1,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionLiftedBasis0_left,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionLiftedBasis0_right,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionLiftedBasis1_left,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertionLiftedBasis1_right,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_liftedGenerator,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_cohomology_liftedGenerator,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_extensionBlock_afterShear,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_extensionBlock_shearDeterminant] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsOriginalInsertionLiftContraction"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualConeHarmonicSection"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualH0,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualH1,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualL,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualX,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualM,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualSection,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualSection_block] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualConeHarmonicSection"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualConeCohomology"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualCoordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualCoordinates_normalized,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualCohomologyMap,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualAdaptedScalar,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualAdaptedScalar_ne_zero,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualAdaptedTransport,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeActualAdaptedTransport_cohomology] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualConeCohomology"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualConeFrames"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameScalar,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameScalar_ne_zero,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameTransport,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameScalar_change,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameTransport_basis_independent] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualConeFrames"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualConeFrameCohomology"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameScalar_adapted,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalConeFrameTransport_cohomology] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualConeFrameCohomology"
  err.flush

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  let err ← IO.getStderr
  err.putStrLn "OWNER BEGIN FaltingsRRActualIntegralConeExterior"
  err.flush
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.originalComplexConeHom_isQuasiIso,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalComplexConeSection,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalComplexOrderedCone,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalComplexConeMatrix,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalComplexConeScalar,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalIntegralExteriorConeTransport,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalIntegralTransport_exterior_square] do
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
      throwError "Unexpected axiom in {name}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "OWNER RETURNED FaltingsRRActualIntegralConeExterior"
  err.flush
