import RequestProject.DRR.ComplexComparison.ExteriorComparison
import Lean
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.DRR.ComplexComparison.coordinateDetTransport,
      ``ArithCoh.DRR.ComplexComparison.coordinateDetTransport_square,
      ``ArithCoh.DRR.ComplexComparison.complexTermBasis,
      ``ArithCoh.DRR.ComplexComparison.integralExteriorCoordinate,
      ``ArithCoh.DRR.ComplexComparison.exteriorConeTransport,
      ``ArithCoh.DRR.ComplexComparison.integral_transport_to_exterior,
      ``ArithCoh.DRR.ComplexComparison.coordinateDetTransport_norm,
      ``ArithCoh.DRR.ComplexComparison.cohomology_transport_norm,
      ``ArithCoh.DRR.ComplexComparison.cohomology_coordinate_transport_norm] do
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
