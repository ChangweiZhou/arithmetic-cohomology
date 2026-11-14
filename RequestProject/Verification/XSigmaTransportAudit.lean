import RequestProject.Archimedean.XSigmaSurfaceDataJ

/-! Axiom audit for the X_σ transport package: `XSigmaSurfaceData` (the inputs of `xSigmaJ`
bundled), its images in shared atlas-level objects (`FiniteHolAtlas`, `LineCocycle`, `SpinData`,
`AtlasMetric`, period matrix, characteristic), the unfolding lemmas of `xSigmaJ`, the atlas-level
volume formula, and `XSigmaJConstant` on bundled data. -/

open ArithCoh.Archimedean

#check @XSigmaSurfaceData
#check @XSigmaSurfaceData.atlas
#check @XSigmaSurfaceData.spinCocycle
#check @XSigmaSurfaceData.spinData
#check @XSigmaSurfaceData.metric
#check @XSigmaSurfaceData.metricO
#check @XSigmaSurfaceData.J_eq
#check @XSigmaSurfaceData.vol_eq_sum_integral
#check @XSigmaJConstant.surfaceData

#print axioms XSigmaSurfaceData
#print axioms xSigmaSurface_compactSpace
#print axioms xSigmaSurface_t2Space
#print axioms XSigmaSurfaceData.atlas
#print axioms XSigmaSurfaceData.spinCocycle
#print axioms XSigmaSurfaceData.spinH
#print axioms XSigmaSurfaceData.spinH_holo
#print axioms XSigmaSurfaceData.spinH_ne_zero
#print axioms XSigmaSurfaceData.spinH_spin
#print axioms XSigmaSurfaceData.spinData
#print axioms XSigmaSurfaceData.areaWeight
#print axioms XSigmaSurfaceData.metric
#print axioms XSigmaSurfaceData.metric_weight
#print axioms XSigmaSurfaceData.atlasO
#print axioms XSigmaSurfaceData.metricO
#print axioms XSigmaSurfaceData.metricO_weight
#print axioms XSigmaSurfaceData.spinWeight
#print axioms XSigmaSurfaceData.spinWeight_eq
#print axioms XSigmaSurfaceData.spinWeight_positive
#print axioms XSigmaSurfaceData.spinWeight_transition
#print axioms XSigmaSurfaceData.lineAtlas
#print axioms XSigmaSurfaceData.lineAtlasO
#print axioms XSigmaSurfaceData.period
#print axioms XSigmaSurfaceData.char
#print axioms XSigmaSurfaceData.char_spec
#print axioms XSigmaSurfaceData.charα
#print axioms XSigmaSurfaceData.charβ
#print axioms XSigmaSurfaceData.char_theta
#print axioms xSigma_zetaZero_formula
#print axioms XSigmaSurfaceData.J
#print axioms XSigmaSurfaceData.logDetS
#print axioms XSigmaSurfaceData.zetaZeroS
#print axioms XSigmaSurfaceData.logDetO
#print axioms XSigmaSurfaceData.zetaZeroO
#print axioms XSigmaSurfaceData.paperLogDetS
#print axioms XSigmaSurfaceData.paperLogDetO
#print axioms XSigmaSurfaceData.vol
#print axioms XSigmaSurfaceData.thetaTerm
#print axioms XSigmaSurfaceData.paperLogDetS_eq
#print axioms XSigmaSurfaceData.paperLogDetO_eq
#print axioms XSigmaSurfaceData.thetaTerm_eq
#print axioms XSigmaSurfaceData.zetaZeroS_formula
#print axioms XSigmaSurfaceData.zetaZeroO_formula
#print axioms XSigmaSurfaceData.J_eq
#print axioms XSigmaSurfaceData.J_eq_expanded
#print axioms XSigmaSurfaceData.partitionWeightO
#print axioms XSigmaSurfaceData.partitionWeightO_of_mem
#print axioms XSigmaSurfaceData.partitionWeightO_of_not_mem
#print axioms XSigmaSurfaceData.vol_eq_sum_integral
#print axioms XSigmaSurfaceData.Admissible
#print axioms XSigmaJConstant.surfaceData
