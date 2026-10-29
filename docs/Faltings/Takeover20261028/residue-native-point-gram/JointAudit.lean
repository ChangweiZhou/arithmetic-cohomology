import FaltingsRRActualResidueNativePointGram
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointCoordinateIsometry
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointCoordinateIsometry
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointCoordinateIsometry_apply
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointCoordinateIsometry_apply
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointCoordinateIsometry_native
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointCoordinateIsometry_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointGreenCore_native_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResiduePointGreenCore_native_inner
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector_native
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector_native
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector_isometry
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector_isometry
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0PointGenericVector_inner
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointMatrix
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointMatrix
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativeWeightedPointMatrix
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativeWeightedPointMatrix
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_eq
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_eq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_det
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_det
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativeWeightedPointMatrix_det
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativeWeightedPointMatrix_det
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_volume
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram_volume
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedResidueTraceScalar_native_gram_volume
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedResidueTraceScalar_native_gram_volume

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedResidueTraceScalar_native_gram_volume)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "native Gram/trace endpoint is not a proved proposition"
      let ex ← withTransparency .all (whnf ty)
      unless ex.getAppFn.isConstOf ``Exists do throwError "actual support order is not produced"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedResidueTraceScalar,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedUnitH0PointGenericLinear,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedUnitH0DetData,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0DetData] do
        unless (ex.find? (fun e => e.isConstOf n)).isSome do throwError "missing actual native object {n}"
      logInfo "PASS literal original native unit/residue bases + true point Gram + SAME trace scalar + produced support order"
      logInfo m!"LITERAL_NATIVE_GRAM_TRACE: {ex}"
