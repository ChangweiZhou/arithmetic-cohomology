import RequestProject.Archimedean.XSigmaJConstant

/-! Axiom audit for `XSigmaJConstant` (cited input C1, stated not proved) and its supporting
definitions: the frame atlas and cocycle of a line, the area transfer, the spin datum, its
characteristic and metric, and the non-vacuity lemmas for the metric data. -/

open ArithCoh.Archimedean

#check @XSigmaJConstant
#check @xSigmaJ
#check @XSigmaSpinDatum
#check @xSigmaSpinCharacteristic
#check @xSigmaSpinMetric
#check @xSigmaAreaToLine
#check @xSigmaLineHolAtlas
#check @xSigmaLineCocycle

#print axioms XSigmaJConstant
#print axioms xSigmaJ
#print axioms xSigmaPaperLogDet
#print axioms xSigmaThetaCharNormSq
#print axioms XSigmaSpinDatum
#print axioms XSigmaSpinDatum.spinData
#print axioms xSigmaSpinCharacteristic
#print axioms xSigmaSpinCharacteristic_spec
#print axioms xSigmaSpinCharacteristic_unique
#print axioms xSigmaSpinMetric
#print axioms xSigmaSpinMetricWeight_transition
#print axioms xSigmaAreaToLine
#print axioms xSigmaLineHolAtlas
#print axioms xSigmaLineCocycle
#print axioms xSigmaLineFrameChart_transition_mem_complexGroupoid
#print axioms xSigmaJ_areaDensity_nonempty
#print axioms xSigmaJ_unitPartition_nonempty
#print axioms xSigmaJ_linePartition_nonempty
