import RequestProject.Archimedean.ThetaFamily.OriginalInsertionPullbackSequence

/-! Complete types and standard-axiom reports for the literal supported
quotient iso, its original projection law, and the short-complex iso.
Only the two small constructed isomorphism definitions are printed. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackQuotientIso
#print axioms ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackQuotientIso
#check @ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackQuotientIso_projection
#print axioms ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackQuotientIso_projection
#check @ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackShortComplexIso
#print axioms ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackShortComplexIso

#print ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackQuotientIso
#print ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackShortComplexIso
