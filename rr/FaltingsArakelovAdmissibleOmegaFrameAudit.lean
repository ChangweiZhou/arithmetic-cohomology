import FaltingsArakelovAdmissibleOmegaClosed
import FaltingsArakelovAdmissibleOmegaGenus
import FaltingsArakelovAdmissibleOmegaFrameChart

/-! Axiom audit for M4 (G05): frame–chart compatibility and the genus reduction. -/

open ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction

-- frame–chart compatibility (formerly a named Prop)
#print axioms arakelovPointCoordinates_section
#print axioms arakelovActualPointEvaluation_eq
#print axioms arakelovFrameCoordAt_change
#print axioms arakelovFrameGenerator_eq_D
#print axioms arakelovPrincipalChart_mem_target
#print axioms arakelovFrameCoord_eq_deriv
#print axioms arakelovPrincipalEval_coordinate
#print axioms arakelovOmegaFrameChartCompatible_holds
#print axioms arakelovOmegaResidueMetric_framed_admissibleOfDegree'
#print axioms arakelovOmegaResidueMetric_omegaAdmissible'
-- genus comparison reduced to GAGA H¹ (rank form)
#print axioms originalArithmeticUnitComplexH1_finrank
#print axioms arakelovDolbeaultH1_finrank_eq_genus
#print axioms arakelovOmegaGenusComparison_of_gagaH1
#print axioms arakelovOmegaResidueMetric_omegaAdmissible_of_gaga
