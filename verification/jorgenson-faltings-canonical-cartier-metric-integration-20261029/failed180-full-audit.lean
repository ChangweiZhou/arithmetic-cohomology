import RequestProject.Faltings.Calculus.ActualCartierCanonicalTensorMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse_isIso
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse_isIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierInverseDualIso
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierInverseDualIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse_evaluation
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse_evaluation
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.cartierFrame_isFrame
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.cartierFrame_isFrame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse_generator
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierDualToInverse_generator
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierInverseDualIso_generator
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalCartierInverseDualIso_generator
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointIso
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCoordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCoordinate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointUnit
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointUnit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCoordinate_unit
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCoordinate_unit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore_norm
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore_norm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore_unit_norm
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore_unit_norm

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCoordinate_unit)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "canonical inverse point-unit receiver not Prop"
      unless ty.getAppFn.isConstOf ``Eq do throwError "not actual original point coordinate equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCoordinate,
          ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointUnit] do
        unless (ty.find? (fun e => e.isConstOf n)).isSome do
          throwError "missing SAME actual canonical point datum {n}"
      logInfo "PASS actual original Cartier canonical-dual point unit coordinateONE;no comparison premise"
      logInfo m!"LITERAL_CANONICAL_POINT_UNIT: {ty}"
