# Checked integral cone determinant transport

The existing `LambdaClass` source and the exact original `IntegralCone` and `ConeTransport` sections now pass through a ten-source narrow closure. The extracted declaration bodies are unchanged.

`IntegralConeSplittingCore` retains the genuine full H0/H1 quasi-isomorphism, integral projective splitting, and actual chain-homotopy shear. `IntegralConeTransportCore` constructs the normalized equivalence of the actual integral determinant lattices and their dual tensor lines. Its determinant-lattice equality, section independence, identity normalization for every differential, and invariance under actual chain homotopies are checked. No scalar or determinant-line equality is supplied as a premise.

The four named checks passed under the existing 180-second/6500-MiB single-compiler limits. All nine ordinary axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`; six retained prerequisite families were reused without rebuilding.

The original module remains an **uncompiled**, import-preserving compatibility facade. Its rank-one regression section is unchanged and uncompiled. Original arithmetic curve/finite-model attachments, composition coherence and the relative two-order supported determinant relation remain separate. Detailed source-bound evidence stays local.
