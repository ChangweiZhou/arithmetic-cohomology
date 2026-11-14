import RequestProject.Archimedean.AnalyticJConstant
import RequestProject.Archimedean.XSigmaJConstant

/-! Axiom audit for `AnalyticJConstant` (cited input C1 over `ℂ`, stated not proved), the generic
analytic surface datum `AnalyticSurfaceData` with its derived `O`/`S` metric data, `J`, the
independence lemma `J_indep`, `vol_eq_sum_integral`, the non-vacuity lemmas, and the vendored
`AtlasScalar` / `PartitionHeatTraceCoefficients` definitions it uses. Also checks that the θ-term is
literally `xSigmaThetaCharNormSq`. -/

open ArithCoh.Archimedean

/-- The generic θ-term is `xSigmaThetaCharNormSq`, by `rfl`. -/
example {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ)
    (ε : ArithCoh.Theta.HalfChar κ) : analyticThetaCharNormSq Ω ε = xSigmaThetaCharNormSq Ω ε :=
  rfl

#check @AnalyticJConstant
#check @AnalyticSurfaceData
#check @AnalyticSurfaceData.J
#check @AnalyticSurfaceData.J_indep
#check @AnalyticSurfaceData.Admissible

#print axioms AnalyticJConstant
#print axioms AnalyticSurfaceData
#print axioms trivialCocycle
#print axioms trivialCocycle_toLineAtlas
#print axioms AnalyticSurfaceData.hspin
#print axioms AnalyticSurfaceData.char
#print axioms AnalyticSurfaceData.char_spec
#print axioms AnalyticSurfaceData.char_unique
#print axioms AnalyticSurfaceData.period
#print axioms AnalyticSurfaceData.lineAtlasO
#print axioms AnalyticSurfaceData.lineAtlasO_eq_trivialCocycle
#print axioms AnalyticSurfaceData.metricO
#print axioms AnalyticSurfaceData.metricO_weight
#print axioms AnalyticSurfaceData.eigenvalueO
#print axioms AnalyticSurfaceData.lineAtlas
#print axioms AnalyticSurfaceData.partitionS
#print axioms AnalyticSurfaceData.areaS
#print axioms AnalyticSurfaceData.spinWeight_transition
#print axioms AnalyticSurfaceData.metricS
#print axioms AnalyticSurfaceData.eigenvalueS
#print axioms AnalyticSurfaceData.Admissible
#print axioms analyticThetaCharNormSq
#print axioms analyticPaperLogDet
#print axioms analyticPaperLogDet_eq
#print axioms analyticPaperLogDet_indep
#print axioms AnalyticSurfaceData.paperLogDetS
#print axioms AnalyticSurfaceData.paperLogDetO
#print axioms AnalyticSurfaceData.vol
#print axioms AnalyticSurfaceData.thetaTerm
#print axioms AnalyticSurfaceData.J
#print axioms AnalyticSurfaceData.J_indep
#print axioms AnalyticSurfaceData.J_eq_expanded
#print axioms AnalyticSurfaceData.vol_eq_sum_integral
#print axioms analytic_partition_nonempty
#print axioms analytic_area_nonempty
#print axioms AtlasPort.scalarLineAtlas
#print axioms AtlasPort.scalarUnitLineMetric
#print axioms AtlasPort.exists_scalarFramePartition
#print axioms AtlasPort.complexFibrePartitionHeatAreaIntegral
#print axioms AtlasPort.complexFibreIntegratedResolventBasisLaplacianEigenvalue
