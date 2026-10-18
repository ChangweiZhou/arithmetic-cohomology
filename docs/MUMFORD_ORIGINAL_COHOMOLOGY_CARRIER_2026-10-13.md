# Original scalar-action cohomology carrier, 2026-10-13

The original sheaf cohomology maps, scalar action and R-linear cohomology map now have a checked narrow core. The declarations H'map, SheafRAction.h'Module, RH and H'mapR retain their original definitions and proof bodies. The checked abelian-sheaf foundation supplies the concrete category instances.

The core producer and its ordinary five-endpoint axiom audit passed local Lean 4.28 checks. The reports contain only propext, Classical.choice and Quot.sound. Detailed verification records remain local.

Five compatibility facades retain their original imports and remaining declarations and re-export the moved definitions. Those broad facades were not compiled in this bounded check.

The next cut is the original scheme base-ring action and literal module-sheaf-isomorphism map on cohomology, followed by the native H0-to-sections square. Original curve H4 transport, global Mumford descent and end-to-end DRR remain open.
