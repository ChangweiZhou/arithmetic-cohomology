import RequestProject.RelativeCanonical.GeometricComplexPointFibre

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.RelativeCanonical.GeometricComplexPointFibre
#print axioms ArithCoh.RelativeCanonical.GeometricComplexPointFibre
#print ArithCoh.RelativeCanonical.GeometricComplexPointFibre

#check @ArithCoh.RelativeCanonical.pointPullbackFrameIso
#print axioms ArithCoh.RelativeCanonical.pointPullbackFrameIso
#print ArithCoh.RelativeCanonical.pointPullbackFrameIso

#check @ArithCoh.RelativeCanonical.geometricComplexUnitFibreIso
#print axioms ArithCoh.RelativeCanonical.geometricComplexUnitFibreIso
#print ArithCoh.RelativeCanonical.geometricComplexUnitFibreIso

#check @ArithCoh.RelativeCanonical.geometricComplexPointFibreCoordinates
#print axioms ArithCoh.RelativeCanonical.geometricComplexPointFibreCoordinates
#print ArithCoh.RelativeCanonical.geometricComplexPointFibreCoordinates
