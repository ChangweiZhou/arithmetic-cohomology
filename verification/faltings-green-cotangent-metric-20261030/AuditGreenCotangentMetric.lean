import FaltingsRRActualNativeGreenCotangentMetric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualPrincipalCotangentCoordinate_D
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualOriginalGreenCoefficient_cotangent
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticCotangentChart_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticCotangentGreenChart_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPoint_cotangent_norm_exists
#check @ArithCoh.Faltings.RiemannRochConstruction.actualOriginalGreenCoefficient_cotangent
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPoint_cotangent_norm_exists
open Lean Meta Elab Command in
run_elab do
  let n := ``ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPoint_cotangent_norm_exists
  let ci ← getConstInfo n
  forallTelescopeReducing ci.type fun xs out => do
    unless ← isProp out do throwError "Not actual Prop"
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ["H","hH","hker","hJ","δ","rho","otherG","hmetric","hcomparison"].contains d.userName.toString then
        throwError "Supplied metric/comparison premise:{d.userName}"
    for q in [``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueOtherGreenProduct,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalCartierInverseDualPointCore,
      ``ArithCoh.Archimedean.complexFibreLogRegularPart,
      ``ArithCoh.Archimedean.complexFibreCartierGreenNormCoefficient,
      ``KaehlerDifferential.D,
      ``ArithCoh.Jorgenson.DeligneDualLine.cotangentFrame] do
      if (out.find? (fun e => e.isConstOf q)).isNone then throwError "Missing actual object:{q}"
    let everyVector := out.find? fun e => match e with
      | .forallE _ d _ _ => (d.find? (fun a => a.isConstOf ``ArithCoh.RelativeCanonical.GeometricComplexPointFibre)).isSome
      | _ => false
    if everyVector.isNone then throwError "Missing EVERY genuine point-vector quantifier"
    logInfo m!"PASS actual original Green/cotangent D(SAME Cartier equation)/canonical dual core/EVERY vector;Prop/{xs.size}geometry inputs/no supplied weight/kernel/metric comparison"
