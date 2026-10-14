# Reuse of the original insertion and Cartier infrastructure

The exact historically checked `InsertionKernel` and `DoubleInsertionCokernel` sources have been received from the Faltings/Mumford donor work. Their unchanged ordinary four-declaration axiom audit passed in the recovered Lean 4.28.0 runtime on 2026-10-14. This restores their lost local build artifacts; it is not a new proof of the existing cokernel-filtration theorem.

The actual kernel inclusions N(-F)(-E) → N(-F) → N give the short exact filtration of their categorical cokernels. Both maps are identified on the literal cokernel projections. No Cartier, finite-flat or transversality hypothesis is needed for that donor theorem.

The exact checked `RelativeCartierCore` is also received. `Insertion.lean` re-exports these original definitions, preserving every previous import and all remaining declaration bodies. Its broad facade has not been compiled in this focused gate. All newly introduced imports are module-backed.

The original C/E/F supported-row specialization, the supported-sheaf identification, its finite Čech models and determinant/Koszul comparison are subsequent receiving steps. This checkpoint does not certify those larger closures or the full DRR theorem.
