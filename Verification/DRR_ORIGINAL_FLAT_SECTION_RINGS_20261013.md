# Original flat affine-section rings

The original base-action section carrier `ΓR` and the original affine-section flatness/torsion-freeness theorems are now checked in a narrow eight-source closure. For a flat scheme morphism to `Spec R`, the section ring of every affine open is flat for the literal `baseHom` action. Over a Dedekind domain it is torsion-free. The existing injective-linear-map descent theorem is retained.

Two producer checks and an ordinary five-report axiom audit passed. Reports use only `propext`, `Classical.choice`, and `Quot.sound`, or no axioms. The only proof adaptation uses the pinned official `Scheme.Hom.flat_appLE` API for the same affine restriction map. Limits were unchanged and no prerequisite was compiled.

Five already-checked support modules are reused from the verified Mumford lineage: the abelian-sheaf Ext foundation, original action/cohomology carrier, original scheme action, underlying module abelian sheaf, and narrow two-chart gluing. The nine compatibility facades move the same declarations atomically and preserve every old public import and unmoved declaration; those broad facades are explicitly **uncompiled**. Detailed source, donor, and execution evidence remains local.

This establishes a genuine input to the original curve finite-projective model. The original Čech comparison, curve cohomology finiteness, and geometric trace attachment remain separate validation tasks.
