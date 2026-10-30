import RequestProject.Faltings.Calculus.ActualCartierTensorPointNormProduct
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct.actualCartierTensorPointNormProduct
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct.actualCartierTensorPointNormProduct
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct.actualCartierTensorPointNormProduct)
    forallTelescopeReducing t fun xs body => do
      unless ← isProp body do throwError "actual metric tensor product not Prop"
      unless xs.size == 19 do throwError "unexpected extra tensor/metric comparison parameter {xs.size}"
      let ex ← withTransparency .all (whnf body)
      forallTelescopeReducing ex fun st eq => do
        unless st.size == 2 && eq.getAppFn.isConstOf ``Eq do
          throwError "not true tensor norm-product on EVERY two original sections"
        for n in [``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore,
            ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso,
            ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore,
            ``ArithCoh.Mumford.ExternalTensorSections.pulledSection,
            ``ArithCoh.SerreLambda.sheafTensorSection,
            ``ArithCoh.RelativeCanonical.geometricComplexPointSection,
            ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift] do
          unless (eq.find? (fun e => e.isConstOf n)).isSome do
            throwError "missing SAME true tensor metric datum {n}"
      logInfo "PASS actual N tensor metric norm-product + SAME global e + canonical Cartier dual + produced Cartier lift;exact19parameters"
      logInfo m!"LITERAL_TRUE_TENSOR_NORM_PRODUCT: {ex}"
