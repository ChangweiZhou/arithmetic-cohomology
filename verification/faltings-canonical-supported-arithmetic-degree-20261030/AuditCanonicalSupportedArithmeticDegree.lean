import FaltingsRRActualCanonicalSupportedArithmeticDegree
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedMetric_commonChart_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportAdjunctionChart
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportAdjunctionChart_spec
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportAdjunctionChart_frame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportPrincipalSection
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportPrincipalSection_spec
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedPointCore
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedPointCore_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedNativeGram
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedNativeGram_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedNativeGram_eq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedArithmeticDeterminantDegree
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalNativeResidueArithmeticDeterminantDegree
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_det
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedPointCore
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedPointCore_native
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedNativeGram_eq
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedArithmeticDeterminantDegree
open Lean Meta Elab Command in
run_elab do
  let ci ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedArithmeticDeterminantDegree
  forallTelescopeReducing ci.type fun xs out => do
    unless ← isProp out do throwError "Not a theorem"
    unless out.getAppFn.isConstOf ``Exists do throwError "Support order not produced"
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ["rho","otherG","H","hH","hJ","hp","D","g","hm","hmetric","e","hcomparison"].contains d.userName.toString then
        throwError "Supplied endpoint/chart/metric data:{d.userName}"
    unless (out.find? (fun e => e.isConstOf ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedNativeGram)).isSome do
      throwError "Actual canonical metric Gram not consumed"
    if (out.find? (fun e => e.isConstOf ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram)).isSome then
      throwError "Old metric-only Gram left in final degree statement"
    logInfo m!"All-place canonical degree: {xs.size} original geometric/Green inputs;support orders produced"
  let ci ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.actualCanonicalSupportedPointCore
  for q in [``ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore,
    ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportAdjunctionChart,
    ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore.supportPrincipalSection] do
    unless (ci.value!.find? (fun e => e.isConstOf q)).isSome do throwError "Missing actual geometric/factor constructor:{q}"
  logInfo "PASS all-place actual canonical tensor metric/native finite determinant degree;ONLY geometric chart choices,produced support order,no metric/RR premise"
