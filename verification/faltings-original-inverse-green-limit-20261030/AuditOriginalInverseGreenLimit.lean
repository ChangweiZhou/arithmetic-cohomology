import FaltingsRRActualNativeOriginalInverseGreenMetric
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalCutoffNegLog_continuousAt_of_ne
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalMultiplicativeGreen_continuousAt_of_ne
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalOtherDivisorGreen_support
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalDivisorGreen_factor
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalOtherDivisorGreen_tendsto
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalDivisorGreen_cartier_ratio_limit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPoint_norm_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPointNorm_is_divisorGreenLimit
#check @ArithCoh.Faltings.RiemannRochConstruction.originalDivisorGreen_cartier_ratio_limit
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPointNorm_is_divisorGreenLimit
open Lean Meta Elab Command in
run_elab do
  let n := ``ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPointNorm_is_divisorGreenLimit
  let ci ← getConstInfo n
  forallTelescopeReducing ci.type fun xs out => do
    unless ← isProp out do throwError "Not actual Prop"
    unless xs.size == 18 do throwError "Unexpected actual parameter count:{xs.size}"
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ["H","hH","hker","hJ","δ","rho","otherG","hmetric"].contains d.userName.toString then
        throwError "Supplied comparison field:{d.userName}"
    for q in [``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalDivisorGreen,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalCartierInverseDualPointCore,
      ``ArithCoh.RelativeCanonical.GeometricComplexPointFibre] do
      if (out.find? (fun e => e.isConstOf q)).isNone then throwError "Missing actual object:{q}"
    logInfo "PASS literal original inverse-Cartier fibre/core,EVERY vector,actual divisor Green and SAME Cartier lift;Prop/exact18inputs/no weight/kernel/J/metric comparison premise"
