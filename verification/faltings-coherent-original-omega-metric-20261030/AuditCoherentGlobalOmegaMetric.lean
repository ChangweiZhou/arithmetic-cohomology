import FaltingsRRActualOriginalOmegaPointMetric
import FaltingsRRActualGlobalOmegaCartierPointMetric
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.nativeAtlasEquationMatrix_normal
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjFrame_transition
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.actual_adjunction_coordinate_ne_zero
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.nonempty_adjunctionChart
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso_raw_coordinates
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso_jacobian_generator_basic
#print axioms ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.actualPoint_omegaAdjKaehler_coefficient_div_jacobian
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPoint_omegaAdjKaehler_pointFibre_div_jacobian
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualOriginalDifferential_point_deriv
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric.actualOmegaCartierPointTensorNorm
#print axioms ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates_refinement
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOriginalOmegaPointCore
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualCotangentPointCoordinate_refinement
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOriginalOmegaPointCore_norm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOriginalOmegaPointCore_refinement
#check @ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPoint_omegaAdjKaehler_pointFibre_div_jacobian
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOriginalOmegaPointCore
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOriginalOmegaPointCore_refinement
open Lean Meta Elab Command in
run_elab do
  let ci ← getConstInfo ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso
  forallTelescopeReducing ci.type fun xs out => do
    unless xs.size == 6 do throwError "Extra global-map premise:{xs.size}"
    unless out.getAppFn.isConstOf ``CategoryTheory.Iso do throwError "Not actual sheaf Iso"
    for q in [``ArithCoh.RelativeCanonical.omegaAdj,``ArithCoh.Archimedean.complexLine] do
      if (out.find? (fun e => e.isConstOf q)).isNone then throwError "Missing actual original object:{q}"
  let ci ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOriginalOmegaPointCore
  forallTelescopeReducing ci.type fun xs out => do
    unless xs.size == 12 do throwError "Extra actual-metric premise:{xs.size}"
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ["rho","otherG","H","hH","hJ","hker","hmetric","e","hcomparison"].contains d.userName.toString then
        throwError "Supplied model/metric/map premise:{d.userName}"
    unless (out.find? (fun e => e.isConstOf ``ArithCoh.RelativeCanonical.GeometricComplexPointFibre)).isSome do
      throwError "Not genuine geometric point fibre"
  let c ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.actualOmegaPointCoordinate
  let v := c.value!
  unless (v.find? (fun e => e.isConstOf ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso)).isSome do
    throwError "Actual global e replaced"
  let c ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaPointMetric.originalOmegaGreenLogCoefficient
  unless (c.value!.find? (fun e => e.isConstOf ``ArithCoh.Archimedean.complexFibreLogRegularPart)).isSome do
    throwError "Original Green regular part replaced"
  logInfo "PASS actual original global omegaAdj/Kaehler Iso/exact6inputs;actual support metric/exact12geometry-Green inputs/literal SAME e+original regular part/no supplied map or metric comparison;WHOLE core refinement"
