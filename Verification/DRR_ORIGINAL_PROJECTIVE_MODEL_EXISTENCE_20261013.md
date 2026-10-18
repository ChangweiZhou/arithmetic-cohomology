# Original finite-projective model construction and comparison

The original existence and comparison producers pass unchanged, followed by eight ordinary reports using only `propext`, `Classical.choice` and `Quot.sound`. The six-source closure reuses three checked predecessor families; no artifact was copied or prerequisite rebuilt.

Over a Dedekind domain, `exists_finiteProjectiveModel` constructs the actual two-term finite-projective model when its original H0 is finite and torsion-free and its full H1 is finite. H1 need not be projective or torsion-free. The existing comparison map between two such models is a quasi-isomorphism over the original complex, is unique up to genuine two-term homotopy, and satisfies identity/composition coherence up to homotopy.

The B7 and B8 declaration blocks were moved verbatim to narrow cores. The original `ProjectiveModel` module retains all old public imports, the shared differential variable, and every remaining declaration as an atomic compatibility facade; that broad facade was not compiled.

For the original arithmetic curve, the source-present `exists_commonCechFiniteModel` must still attach its actual H0/H1 finiteness, H0 torsion-freeness, ambient Cech comparison and amplitude-one facts. This tranche does not claim those geometric inputs or the trace/GAGA comparison. Detailed bindings and verification evidence stay local.
