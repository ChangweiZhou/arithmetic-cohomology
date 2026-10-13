import RequestProject.DRR.Divisor.OriginalTwoOrderIntegralQuotientShearEquiv

/-!
# DRR Round 30 — UNRUN original geometric/finite connecting and square-zero audit

SOURCE candidate chain, no Lean compilation/CI/axiom printing:

A. The original sheaf-induced geometric double kernel S6 source
   and total-cokernel E/F order swaps respect the same ACTUAL
   integral Snake connecting homomorphism, even when H1 is nonzero.
B. The R27 staged-to-direct theta correction transports the
   finite original connecting class to the geometric S6 one
   through genuine original H1 model equivalences.
C. The R24 original E/F-vs-F/E finite kernel model comparison
   has the true original geometric H1 order-swap under its
   already constructed chain homotopy.
D. Thus the forced theta/geometric quotient transition and
   R29 strict finite quotient transition are BOTH natural
   for the SAME original full H1 connecting comparison.
E. Their difference Omega maps actual im(delta_EF) into the
   reverse original connecting KERNEL, not all H0(Q_FE).
F. The actual integral quotient shear
   S := forced.symm ∘ (strict-forced)
   maps into ker(delta_EF), kills that kernel, and has S²=0.
G. The full strict quotient map equals forced ∘ (id+S).
   The true O_K-linear equivalence id+S has integral inverse
   id-S; thus strict itself is an equivalence on all quotient H0.

Mathematical but NOT YET LEAN-CERTIFIED DETerminant corollary:
over integral domain O_K, finite-projective determinant(id+S)=1
after fraction-field base extension; see
docs/DRR/ROUND30_SQUARE_ZERO_DETERMINANT_NOTE.md.

REMAINING:
- formalize the determinant-one shear on the ACTUAL integral
  determinant lattices (not only a free K-vector space);
- attach it to BOTH original supported E/F-vs-F/E 3x3
  graded finite-projective filtered determinant maps;
- exact original quotient-factor Koszul permutation;
- equality of both originally published arithmeticTwoStageInsertion
  maps and canonical global integral CUBE/VAR, D1, D3-D7.

All probes below intentionally UNEXECUTED.
-/

#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelGeometricS6_order_inclusionSquare
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelGeometricS6_order_connecting
#print axioms ArithCoh.DRR.Divisor.originalDoubleKernelDirectFiniteExact
#print axioms ArithCoh.DRR.Divisor.originalStagedToDirectTotalConnecting_naturality
#print axioms ArithCoh.DRR.Divisor.originalDirectTotalFiniteConnecting_toGeometric
#print axioms ArithCoh.DRR.Divisor.originalStagedTotalConnecting_toGeometric
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderKernelFiniteH1_geometric
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderForcedConnecting_naturality
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefect_mem_reverseKer
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefectToReverseKer
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderConnectingImageDefectToReverseKer_val
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderForcedConcentratedH0Equiv
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderIntegralQuotientShear
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderIntegralQuotientShear_mem_firstKer
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderIntegralQuotientShear_vanishes_on_firstKer
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderIntegralQuotientShear_square_zero
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictQuotient_eq_forced_comp_shear
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderIntegralQuotientShearEquiv
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderIntegralQuotientShearEquiv_apply
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictFiniteQuotientEquiv
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictFiniteQuotientEquiv_toLinearMap
#print axioms ArithCoh.DRR.Divisor.originalTwoOrderStrictSplitQuotient_H0_bijective
