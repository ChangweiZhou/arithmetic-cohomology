import RequestProject.DRR.Divisor.OriginalSupportedH0DeterminantExchange
import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Determinant

/-!
# DRR Round 22 original double-supported cohomology and quotient determinant audit

This audit records the ACTUAL producer chain:
- exact forgetful functor applied to the original supported ShortExact,
- O_K-linear Ext LES in H0 and H1, finite-flat-end H1 vanishing,
- the TWO actual supported geometric H0 short exact rows,
- finite projectivity of the SAME global total quotient H0,
- the SAME original total S6 H0 determinant lattice,
- real integral determinant maps of both original H0 exact rows
  and their integral comparison exchange.

Not included: graded Koszul sign / comparison to both original
arithmeticTwoStageInsertion maps / canonical global CUBE / metric.

ALL probes below are UNRUN. No Lean compilation or kernel
certification was performed; declarations are source candidates.
-/

#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedAbelianShortComplex
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedAbelianShortExact
#print axioms ArithCoh.DRR.Divisor.middleH1_subsingleton_of_supportedEnds
#print axioms ArithCoh.DRR.Divisor.supportedH0ExactRowOfAcyclicFirst
#print axioms ArithCoh.DRR.Divisor.originalInnerSupportedH1_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalOuterSupportedH1_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH1_subsingleton
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0Row
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0Row_i
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0Row_q
#print axioms ArithCoh.DRR.Divisor.originalInnerSupportedH0_finite
#print axioms ArithCoh.DRR.Divisor.originalOuterSupportedH0_finite
#print axioms ArithCoh.DRR.Divisor.originalInnerSupportedH0_projective
#print axioms ArithCoh.DRR.Divisor.originalOuterSupportedH0_projective
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0_finite
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0_projective
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0DetData
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6H0_finite
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6H0_projective
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedS6H0DetData
#print axioms ArithCoh.DRR.Divisor.originalDoubleOtherSupportedAbelianShortExact
#print axioms ArithCoh.DRR.Divisor.originalDoubleOtherSupportedH0Row
#print axioms ArithCoh.DRR.Divisor.originalInnerSupportedH0DetData
#print axioms ArithCoh.DRR.Divisor.originalOuterSupportedH0DetData
#print axioms ArithCoh.DRR.Divisor.originalSupportedH0DeterminantEF
#print axioms ArithCoh.DRR.Divisor.originalSupportedH0DeterminantFE
#print axioms ArithCoh.DRR.Divisor.originalSupportedH0DeterminantExchange
#print axioms ArithCoh.DRR.Divisor.originalSupportedH0DeterminantExchange_triangle
