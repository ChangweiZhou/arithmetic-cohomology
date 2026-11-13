import RequestProject.Archimedean.ThetaFamily.OriginalInsertionPullbackComparison

/-! Complete types and axiom reports for the same-map insertion comparison.
The literal iso print retains the exact original ideal map, tensor comparison,
source and target kernel isomorphisms, and all genuine frame/rank-one inputs. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackIso
#print axioms ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackIso
#check @ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackIso_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackIso_inclusion

#print ArithCoh.Archimedean.ThetaFamily.originalInsertionPullbackIso
