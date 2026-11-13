import FaltingsRRActualInverseGreenFrameMetric
import FaltingsRRActualNativeOriginalInverseGreenMetric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeCurvePoint_range
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeCurveEvaluation
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInverseDualPointCoordinate_section
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInversePointUnit_restrict
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInverseCartierPointEvaluation_restrict
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInverseDualPointCoordinate_transition
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInverseDualPointCoordinate_Cartier
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInverseCartierPointTransition_ne_zero
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCartierGreenCoefficient_Cartier
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCartierPointTransition_scalar_restrict
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualCartierPointTransition_scalar_ne_zero
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInverseGreenMetric_CartierFrame_independent
#print axioms ArithCoh.Archimedean.chartCartierGreenNormCoefficient_change
#print axioms ArithCoh.Archimedean.complexFibrePrincipalGreenNormCoefficient_change
#check @ArithCoh.Faltings.RiemannRochConstruction.actualInverseDualPointCoordinate_Cartier
#check @ArithCoh.Faltings.RiemannRochConstruction.actualCartierGreenCoefficient_Cartier
#check @ArithCoh.Faltings.RiemannRochConstruction.actualInverseGreenMetric_CartierFrame_independent
open Lean Meta Elab Command in
run_elab do
  let n := ``ArithCoh.Faltings.RiemannRochConstruction.actualInverseGreenMetric_CartierFrame_independent
  let ci ← getConstInfo n
  forallTelescopeReducing ci.type fun xs out => do
    unless ← isProp out do throwError "Not actual Prop"
    unless xs.size == 22 do throwError "Unexpected parameter count:{xs.size}"
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ["H","Hx","Hy","hH","hHx","hHy","hker","hJ","δ","rho","otherG","hmetric","hcomparison"].contains d.userName.toString then
        throwError "Supplied metric/comparison premise:{d.userName}"
    for q in [``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueOtherGreenProduct,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalCartierInverseDualPointCore,
      ``ArithCoh.RelativeCanonical.GeometricComplexPointFibre] do
      if (out.find? (fun e => e.isConstOf q)).isNone then throwError "Missing actual object:{q}"
    let everyVector := out.find? fun e => match e with
      | .forallE _ d _ _ => (d.find? (fun a => a.isConstOf ``ArithCoh.RelativeCanonical.GeometricComplexPointFibre)).isSome
      | _ => false
    if everyVector.isNone then throwError "Missing EVERY genuine point-vector quantifier"
    logInfo "PASS actual two Cartier frames/SAME canonical dual cores/FULL original Green coefficients/EVERY genuine vector;Prop/exact22inputs/no weights or metric/comparison premise"
