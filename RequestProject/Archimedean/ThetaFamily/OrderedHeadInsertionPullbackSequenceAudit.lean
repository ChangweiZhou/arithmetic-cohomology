import RequestProject.Archimedean.ThetaFamily.OrderedHeadInsertionPullbackSequence

/-! Fresh guarded audit after preserving an excluded unsaved-guard run.

Complete types and standard-axiom reports for the actual ordered row
comparison and its literal middle identity. The geometric frame-choice
proof is deliberately not printed; the small generic row construction is. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullbackShortComplexIso
#print axioms ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullbackShortComplexIso
#check @ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullbackShortComplexIso_middle
#print axioms ArithCoh.Archimedean.ThetaFamily.orderedHeadInsertionPullbackShortComplexIso_middle

#print ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackShortComplexIso
