import RequestProject.Jorgenson.ForwardJorgensonCitedInputs
import RequestProject.Jorgenson.ForwardDeligneDualLineActual
import RequestProject.Jorgenson.ForwardJorgensonZetaContinuity
import RequestProject.Jorgenson.ModelHeat.ConjugateFamily

/-! Axiom audit for the Phase 0 fixes (2026-10-30). -/

-- ForwardJorgensonCitedInputs: concrete objects
#print axioms ArithCoh.Jorgenson.CitedInputs.baseAtlasMetric
#print axioms ArithCoh.Jorgenson.CitedInputs.baseAtlasMetric_weight
#print axioms ArithCoh.Jorgenson.CitedInputs.baseLineAtlas
#print axioms ArithCoh.Jorgenson.CitedInputs.basePartition
#print axioms ArithCoh.Jorgenson.CitedInputs.baseArea
#print axioms ArithCoh.Jorgenson.CitedInputs.baseUnitMetric
#print axioms ArithCoh.Jorgenson.CitedInputs.baseStructureConst
#print axioms ArithCoh.Jorgenson.CitedInputs.baseSpinEigenvalue
#print axioms ArithCoh.Jorgenson.CitedInputs.baseSpinLogDet
#print axioms ArithCoh.Jorgenson.CitedInputs.BaseSpinNoHarmonic
#print axioms ArithCoh.Jorgenson.CitedInputs.plumbingStructureConst
#print axioms ArithCoh.Jorgenson.CitedInputs.plumbingStructureConst_eq
#print axioms ArithCoh.Jorgenson.CitedInputs.plumbingSpinLogDet
-- ForwardJorgensonCitedInputs: C3 / C4 Props and their glue
#print axioms ArithCoh.Jorgenson.CitedInputs.MatchedMarkedDisks
#print axioms ArithCoh.Jorgenson.CitedInputs.Theorem311Compact
#print axioms ArithCoh.Jorgenson.CitedInputs.Theorem312Compact
#print axioms ArithCoh.Jorgenson.CitedInputs.Theorem312Cusped
#print axioms ArithCoh.Jorgenson.CitedInputs.SCuspErasing
#print axioms ArithCoh.Jorgenson.CitedInputs.SCuspErasingLimit
#print axioms ArithCoh.Jorgenson.CitedInputs.SCuspErasingRIndependence
#print axioms ArithCoh.Jorgenson.CitedInputs.sCuspErasing_of_limit_of_rIndependence
#print axioms ArithCoh.Jorgenson.CitedInputs.theorem312Compact_of_cusped
#print axioms ArithCoh.Jorgenson.CitedInputs.theorem312Compact_iff_exists_cusped
#print axioms ArithCoh.Jorgenson.CitedInputs.CitedInputC3
#print axioms ArithCoh.Jorgenson.CitedInputs.TargetC4
-- ForwardDeligneDualLineActual
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.complexFibreLineFrameCoefficient_actualSerreIndex
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.actualComplementaryEquivSerreTargetHolomorphic
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.actualComplementaryEquivSerreTargetIntegratedH0
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.actualSerreDualMap
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.actualSerreDualMap_inner
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.actualSerreDualMap_norm
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.hH1_serre_actual
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.spectralNorm_lineMetric_serreData_actual
#print axioms ArithCoh.Jorgenson.DeligneDualLineActual.spectralNorm_lineMetric_bgsTwelve_serreData_actual
-- Docstring-only edits: statements unchanged
#print axioms ArithCoh.Jorgenson.ZetaContinuity.theorem_3_12
#print axioms ArithCoh.Jorgenson.ZetaContinuity.theorem_3_11
#print axioms ArithCoh.Jorgenson.ModelHeat.conjKernel_sub_le
#print axioms ArithCoh.Jorgenson.ModelHeat.conjKernel_le_gaussian

-- Exact-type checks: the actual atlas has the hypothesis type of the Lemma 1.3 / Serre files.
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.RelativeCanonical in
noncomputable
example {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    (σ : K →+* ℂ)
    (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
      (ArithCoh.Archimedean.genericFibreMap C.toProjectiveFlatRelativeCurve)) :
    DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) :=
  ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjDerivativeFrameAtlas C σ hSmooth
