import RequestProject.Faltings.Calculus.ForwardVerticalStalkQuotientComparison

/-!
# Focused Faltings forward H×V stalk / Cartier base-change audit

Run with the PINNED Lean toolchain, per-file, before reporting any
of these as compiler/kernel verified. This file is a CHECK DRIVER,
not a successful verification receipt. No full Faltings umbrella
or already-imported main analytic theory is rebuilt here.
-/

#check ArithCoh.Faltings.Calculus.quotientKerSupEquivQuotientMap
#check ArithCoh.Faltings.Calculus.quotientKerSup_isArtinianRing_of_quotientMap
#check ArithCoh.Faltings.Calculus.quotientKerSup_length_ne_top_of_quotientMap
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_surfaceQuotientEquivHorizontalQuotient
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_localLength_finite_of_horizontalQuotient

#print axioms ArithCoh.Faltings.Calculus.quotientKerSupEquivQuotientMap
#print axioms ArithCoh.Faltings.Calculus.quotientKerSup_isArtinianRing_of_quotientMap
#print axioms ArithCoh.Faltings.Calculus.quotientKerSup_length_ne_top_of_quotientMap
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_surfaceQuotientEquivHorizontalQuotient
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_localLength_finite_of_horizontalQuotient
