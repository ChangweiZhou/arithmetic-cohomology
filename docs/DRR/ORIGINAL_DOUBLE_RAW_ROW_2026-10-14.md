# Original double-Cartier raw quotient row

`OriginalDoubleInsertionCokernelCore` and its ordinary five-declaration axiom audit passed in the focused Lean 4.28.0 runtime on 2026-10-14. All five reports use only `propext`, `Classical.choice`, and `Quot.sound`.

The receiver keeps the original projective arithmetic curve C, relative Cartier divisors E/F, and original module sheaf N. Its two morphisms remain the literal kernel inclusions N(-F)(-E) → N(-F) → N. The unchanged original total quotient is their composite cokernel. The original raw cokernel row is short exact by direct specialization of the previously checked `doubleInsertionCokernel_shortExact` donor. The original map definitions and public signatures are preserved; the local rank-one arguments remain compatibility parameters in the raw-row mono/exactness statements. No exactness or determinant comparison is supplied as a premise.

Fifteen original declarations were moved from four broad owners into this narrow core. Ten declaration blocks are unchanged; five proof bodies now directly use kernel-inclusion monicity or the existing cokernel-filtration donor. The four original owner facades keep all previous imports and every unmoved declaration, and re-export the new checked module. Those broad facades were not compiled by this gate.

Nine previously accepted producer families were reused, including the original curve records, Cartier record and insertion donors. The selected producer/audit closure has eleven sources. No Čech or global cohomology closure was rebuilt.

Next: identify the raw endpoint cokernels with the original supported restriction sheaves using the existing `InsertionSupportedQuotient` donor, then certify the original supported H0/S6 and graded determinant receivers. The raw-row result does not establish the full supported determinant/Koszul comparison, CUBE/VAR, or the DRR theorem.
