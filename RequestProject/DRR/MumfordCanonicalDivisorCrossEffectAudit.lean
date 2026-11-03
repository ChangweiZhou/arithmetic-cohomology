import RequestProject.DRR.MumfordCanonicalDivisorCrossEffect

/-!
Focused CP1 audit of the ORIGINAL S6 canonical-divisor cross-effect.
The geometric inputs are only actual twistDown sheaf isomorphisms,
not a Mumford map or a line-class comparison. Actual kernel and
transitive-axiom verification has NOT been performed yet.
-/

#check @ArithCoh.DRR.MumfordCanonicalDivisor.omegaSquaredSheaf
#check @ArithCoh.DRR.MumfordCanonicalDivisor.omegaSquared_locallyRankOne
#check @ArithCoh.DRR.MumfordCanonicalDivisor.insertOmegaFromCanonicalDivisor
#check @ArithCoh.DRR.MumfordCanonicalDivisor.insertOmegaSquaredFromCanonicalDivisor
#check @ArithCoh.DRR.MumfordCanonicalDivisor.canonicalDivisorCrossEffect
#check @ArithCoh.DRR.MumfordCanonicalDivisor.serreNormalizeCrossEffect
#check @ArithCoh.DRR.MumfordCanonicalDivisor.serreNormalizedCanonicalDivisorCrossEffect

#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.omegaSquared_locallyRankOne
#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.insertOmegaFromCanonicalDivisor
#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.insertOmegaSquaredFromCanonicalDivisor
#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.canonicalDivisorCrossEffect
#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.canonicalDivisorCrossEffect_on_inserted_element
#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.serreNormalizeCrossEffect
#print axioms ArithCoh.DRR.MumfordCanonicalDivisor.serreNormalizedCanonicalDivisorCrossEffect
