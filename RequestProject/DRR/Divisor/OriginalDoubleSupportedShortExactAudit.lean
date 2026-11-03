import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0Transport

/-!
# DRR Round 21: genuine two-filtration global supported ShortExact + S6 H0

All definitions refer to the original nonacyclic arithmetic curve,
its actual finite-flat Cartier divisors E,F, the original sheaf N,
and the SAME total global cokernel sheaf Q_EF(N).

This source audits the real sheaf short exact derivation:
  - original outer Cartier mono from insertionSequence_shortExact;
  - isPullback of the original inclusion square;
  - pinned Abelian.mono_cokernel_map_of_isPullback;
  - the original snake-lemma kernel-cokernel exact sequence;
  - original finite-flat supported quotient cokernel isomorphisms;
  - short exactness of E/F and F/E rows over the same Q_EF;
  - unchanged original S6 H0 naturality for each of four arrows.

NO Lean compilation, CI or #print axioms execution was performed.
All new declarations remain UNVERIFIED source candidates.
-/

#print axioms ArithCoh.DRR.Divisor.originalDoubleRawCokernelShortComplex
#print axioms ArithCoh.DRR.Divisor.originalDoubleRawCokernel_mono
#print axioms ArithCoh.DRR.Divisor.originalDoubleRawCokernel_epi
#print axioms ArithCoh.DRR.Divisor.originalDoubleRawCokernel_shortExact
#print axioms ArithCoh.DRR.Divisor.originalOuterCokernelIsoSupport
#print axioms ArithCoh.DRR.Divisor.originalOuterCokernelIsoSupport_projection
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedShortComplex
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedShortComplexIso
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedShortExact
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedOtherShortComplex
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedOtherShortComplexIso
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedOtherShortExact
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0_inner_naturality
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0_last_naturality
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedCechFromOther
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0_other_naturality
#print axioms ArithCoh.DRR.Divisor.originalDoubleSupportedH0_first_naturality
