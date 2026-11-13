import FaltingsRRActualResidueNativeArithmeticDegree
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalNativeResidueArithmeticDeterminantDegree
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalNativeResidueArithmeticDeterminantDegree
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalNativeResidueArithmeticDeterminantDegree)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "arithmetic degree receiver is not a proved proposition"
      let ex ← withTransparency .all (whnf ty)
      unless ex.getAppFn.isConstOf ``Exists do throwError "actual support orders were not produced"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalSupportedUnitH0DetData,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueH0DetData,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueNativePointGram,
          ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueOtherGreenProduct,
          ``FractionalIdeal.absNorm,``NumberField.InfinitePlace.mult] do
        unless (ex.find? (fun e => e.isConstOf n)).isSome do throwError "missing actual native degree datum {n}"
      logInfo "PASS literal native finite absNorm + actual point Gram + infinite-place weights + actual Green interaction"
      logInfo m!"LITERAL_NATIVE_ARITHMETIC_DEGREE: {ex}"
