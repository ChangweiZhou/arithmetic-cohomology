import RequestProject.Faltings.Calculus.ForwardFiniteFlatVerticalQuotient

/-!
# Faltings 1984 forward §2: true finite-algebra vertical quotient audit

Reuses original DRR.Divisor.isArtinianRing_quotient. The resulting
finite module length is for B/vB, not yet for a surface-local stalk
O_(X,x)/(I_H+I_v) without the geometric fibre-stalk comparison.

This is a source-only checker. Execute with pinned Lean and run
#print axioms only after successful focused typechecking.
-/

#check ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedIdeal
#check ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedIdeal_contains_nonzero
#check ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedQuotient_isArtinian
#check ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedQuotient_length_ne_top

#print axioms ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedIdeal_contains_nonzero
#print axioms ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedQuotient_isArtinian
#print axioms ArithCoh.Faltings.Calculus.numberFieldVerticalExtendedQuotient_length_ne_top
