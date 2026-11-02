import RequestProject.Faltings.Calculus.ActualCartierTensorPointSections
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections.actualCartierTensorPointSectionCoordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections.actualCartierTensorPointSectionCoordinate
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections.actualCartierTensorPointSectionCoordinate)
    forallTelescopeReducing t fun xs body => do
      unless ← isProp body do throwError "actual tensor section receiver not Prop"
      unless xs.size == 13 do throwError "unexpected extra endpoint hypothesis {xs.size}"
      unless (body.find? (fun e => e.isConstOf
        ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate)).isSome do
        throwError "missing SAME actual N point coordinate"
      let ex ← withTransparency .all (whnf body)
      forallTelescopeReducing ex fun st eq => do
        unless st.size == 2 && eq.getAppFn.isConstOf ``Eq do
          throwError "not actual point-coordinate product on EVERY two original sections"
        for n in [``ArithCoh.RelativeCanonical.geometricComplexPointSection,
            ``ArithCoh.SerreLambda.sheafTensorSection] do
          unless (eq.find? (fun e => e.isConstOf n)).isSome do
            throwError "missing true tensor/point section map {n}"
      logInfo "PASS SAME actual N point coordinate + EVERY genuine tensor section + exact13parameters/no compatibility premise"
      logInfo m!"LITERAL_TENSOR_POINT_SECTION_PRODUCT: {ex}"
