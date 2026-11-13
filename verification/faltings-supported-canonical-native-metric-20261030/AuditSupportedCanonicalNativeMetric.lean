import FaltingsRRActualSupportedNativeGram
#print axioms RootPrescribedAdjunction.exists_actual_prescribed_adjunctionChart
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticAdjunctionCotangentChart_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeArithmeticAdjunctionGreenChart_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.originalInverseGreenPoint_adjunction_norm_exists
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct.actualCartierTensorPointNormProduct
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResidueRestrictionFrame_unit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualOriginalTensorCoordinate_rootFrame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualNativeOriginalPointCoordinate_eq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointIsometry
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedCartierJacobian_ne_zero
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_inner
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalCoordinate_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalJacobian_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalGreenCoefficient
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_native_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore
#check @ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalGreenCoefficient
#check @ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_native
#check @ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_native_inner
open Lean Meta Elab Command in
run_elab do
  let ci ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore_native
  forallTelescopeReducing ci.type fun xs out => do
    unless out.getAppFn.isConstOf ``Eq do throwError "Missing literal WHOLE core equality"
    unless ← isProp out do throwError "Not proof"
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ["rho","otherG","H","hH","hJ","hker","hp","hmetric","e","hcomparison"].contains d.userName.toString then
        throwError "Supplied endpoint comparison:{d.userName}"
    for q in [``ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointGreenCore] do
      if (out.find? (fun e => e.isConstOf q)).isNone then throwError "Missing actual core:{q}"
    logInfo m!"Actual WHOLE core equality has {xs.size} geometric/Green inputs,no endpoint comparison"
  let ci ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedOriginalTensorCore
  for q in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueOtherGreenProduct,
    ``ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar.nativeSupportSquare,
    ``ArithCoh.Faltings.RiemannRochConstruction.SupportedOriginalTensorMetric.actualSupportedCartierJacobian_ne_zero] do
    let mut bodies := #[ci.value!]
    let mut found := false
    for _ in [:4] do
      let mut next := #[]
      for b in bodies do
        if (b.find? (fun e => e.isConstOf q)).isSome then found := true
        for n in b.getUsedConstants do
          if ci.name.isPrefixOf n then
            let c ← getConstInfo n
            if let some v := c.value? then next := next.push v
      bodies := next
    unless found do throwError "Missing actual producer:{q}"
  logInfo "PASS literal WHOLE canonical/native core,EVERY actual supported vector pair,original Green coefficient,produced support square/J;no rho/OTHERG/metric-comparison premise"
