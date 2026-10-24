import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRRActualArithmeticPointDeterminant04
import Lean

/- This is a real mixed-import check of existing original components in the
same coherent dependency environment. It is not a proof or acceptance of
originalArithmeticInsertion_point, the full horizontal increment, or Riemann–Roch.
All target names are copied from the existing mandatory component audits. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required for the component union"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticExteriorToPointLambda_contraction,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointLambdaEquiv_cohomology,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointLambdaEquiv_cohomologyCoordinate,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalModelDeterminantComparison_point,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalModelDeterminantComparison_canonical_point,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_contraction_inverse,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleProduct_contraction,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Left,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH1Left,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Middle,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH1Middle,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Quotient,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_inclusion0,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_projection,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_connecting,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_inclusion1,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointH0,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointExterior,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointH0_pullback,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPoint_basis,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticQuotientPointExterior_tmul] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original component declaration is missing: {name}"
    let err ← IO.getStderr
    err.putStrLn s!"COMPONENT_UNION TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"COMPONENT_UNION TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"COMPONENT_UNION AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in the original component union {name}: {axioms}"
    err.putStrLn s!"COMPONENT_UNION AXIOMS RETURNED {name}"
    err.flush
  let err ← IO.getStderr
  err.putStrLn "COMPONENT_UNION ALL 21 ORIGINAL TARGET GATES RETURNED; NO FINAL INSERTION THEOREM CLAIM"
  err.flush
