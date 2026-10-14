# Checked reuse: actual Cartier H0 projectivity

The original finite-flat Cartier divisor proofs are now available through a narrow checked import. `CartierH0ProjectiveCore` retains the exact original bodies of `baseSec_mul_eq_zero`, `sections_eq_zero_of_smul`, `H0_isTorsionFree` and `H0_projective`. `FiniteTorsionFreeProjectiveCore` retains the original Dedekind-module projectivity lemma. These source bodies match the historically accepted proofs; the new module files were checked independently.

The actual structural map of E supplies flatness. Genuine local rank-one frames imply torsion-free sections and native H0. The final projectivity theorem still requires that this actual H0 module is finite. It does not introduce a norm isomorphism, a determinant equality, or an H1-vanishing premise.

Both new producers and the ordinary six-declaration audit passed Lean 4.28. Every report uses only `propext`, `Classical.choice` and `Quot.sound`. The unchanged LocalLineFramesCore was restored first and retained; eighteen other checked project families were reused.

The original ModuleDet and NormLineProjective facades are included atomically to re-export the moved declarations. Every prior import and unmoved declaration body is preserved. These two broad facades remain UNCOMPILED, so their complete import compatibility is not asserted by this narrow check. No broad rebuild was performed.

The checked donor serves the original B/P/T projectivity input in OriginalS6DivisorFiniteProjectiveNormModules and DRR's original supported-H0 receiver. Their concrete finite-H0 specialization is a separate join. A direct proof that the original Cartier algebra B is finite from E's finite structural morphism is prepared but is not checked or included in this packet. Original P/T invertibility and chart transport, the literal determinant ideals, global norm/Deligne presentation independence, canonical Mumford section and orders, and the metric comparison remain open.
