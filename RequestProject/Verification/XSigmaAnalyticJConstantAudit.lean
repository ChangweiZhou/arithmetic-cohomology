import RequestProject.Archimedean.XSigmaAnalyticJConstant

/-! Axiom audit for `XSigmaAnalyticJConstant` (cited input C1, analytic-spin variant, stated not
proved), the analytic spin datum `XSigmaAnalyticSurfaceData` and its derived metric data, `J`, the
independence lemma `J_indep`, and the vendored AtlasPort eigenvalues it uses. -/

open ArithCoh.Archimedean

#check @XSigmaAnalyticJConstant
#check @XSigmaAnalyticSurfaceData
#check @XSigmaAnalyticSurfaceData.J
#check @XSigmaAnalyticSurfaceData.J_indep
#check @XSigmaAnalyticSurfaceData.Admissible
#check @XSigmaAnalyticSurfaceData.eigenvalueS

#print axioms XSigmaAnalyticJConstant
#print axioms XSigmaAnalyticSurfaceData
#print axioms XSigmaAnalyticSurfaceData.hspin
#print axioms XSigmaAnalyticSurfaceData.char
#print axioms XSigmaAnalyticSurfaceData.char_spec
#print axioms XSigmaAnalyticSurfaceData.char_unique
#print axioms XSigmaAnalyticSurfaceData.lineAtlas
#print axioms XSigmaAnalyticSurfaceData.partitionS
#print axioms XSigmaAnalyticSurfaceData.areaS
#print axioms XSigmaAnalyticSurfaceData.spinWeight_transition
#print axioms XSigmaAnalyticSurfaceData.metricS
#print axioms XSigmaAnalyticSurfaceData.eigenvalueS
#print axioms XSigmaAnalyticSurfaceData.Admissible
#print axioms XSigmaAnalyticSurfaceData.zetaS
#print axioms XSigmaAnalyticSurfaceData.logDetS
#print axioms XSigmaAnalyticSurfaceData.zetaZeroS
#print axioms XSigmaAnalyticSurfaceData.paperLogDetS
#print axioms XSigmaAnalyticSurfaceData.paperLogDetO
#print axioms XSigmaAnalyticSurfaceData.vol
#print axioms XSigmaAnalyticSurfaceData.thetaTerm
#print axioms XSigmaAnalyticSurfaceData.J
#print axioms XSigmaAnalyticSurfaceData.logDetS_eq
#print axioms XSigmaAnalyticSurfaceData.zetaZeroS_eq
#print axioms XSigmaAnalyticSurfaceData.J_eq_expanded
#print axioms XSigmaAnalyticSurfaceData.zetaS_control_indep
#print axioms XSigmaAnalyticSurfaceData.J_indep
#print axioms xSigmaAnalytic_area_nonempty
#print axioms xSigmaAnalytic_partition_nonempty
#print axioms AtlasPort.complexFibreIntegratedResolventBasisLaplacianEigenvalue
#print axioms AtlasPort.complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
#print axioms AtlasPort.complexFibreIntegratedResolventHilbertBasis_laplacian
