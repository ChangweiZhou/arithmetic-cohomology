import RequestProject.Archimedean.ThetaFamily.OneGraphPointInsertion

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open ArithCoh.Archimedean.ThetaFamily

#print axioms oneGraphSection
#print axioms oneGraphSection_first
#print axioms oneGraphSection_projection
#print axioms oneGraphSection_isClosed
#print axioms oneGraphQuotient
#print axioms oneGraphRestrictionIso
#print axioms oneGraphSupportedCancel
#print axioms oneGraphQuotientIso
#print axioms oneGraphQuotientIso_projection
#print axioms oneGraphQuotientPointEquiv
#print axioms oneGraphPointInsertion
#print axioms oneGraphPointInsertion_tmul

#check @oneGraphQuotientIso
#check @oneGraphQuotientIso_projection
#check @oneGraphQuotientPointEquiv
#check @oneGraphPointInsertion
#check @oneGraphPointInsertion_tmul

#print oneGraphQuotient
#print oneGraphQuotientIso
#print oneGraphPointInsertion
