# Actual common finite model and S3B comparison

The finite-model comparison gate is checked. For a genuine projective flat
arithmetic curve C and locally rank-one L, `CommonCechFiniteModel` constructs a
finite projective two-term model P and an actual quasi-isomorphism
`u : P → C_F`, where F is the actual closed-immersion pushforward of L and C_F
is its existing projective-space Čech complex. This is literally the target
of the proved S3B augmentation `epsilon : T_F → C_F`.

`ArithmeticS3BComparison` supplies an actual map `v : P → T_F` and a genuine
chain homotopy from `v ≫ epsilon` to u. It proves v a quasi-isomorphism. Both P
and the untruncated S3B total T_F are proved K-projective, so the full shifted
dual map `D_N(v)` is also a quasi-isomorphism. Composing the already checked
S3B trace with this map gives `arithmeticS3BFiniteTrace : G_F → D_N(P)` and
proves it a quasi-isomorphism.

The construction takes no supplied finite-model comparison map, no
quasi-isomorphism hypothesis, and no K-projectivity hypothesis on C_F. The
general ambient version takes `0 < C.dimension`; for the actual LCI input
this follows from `codimension + 1 = dimension`.

`FiniteModelShiftedDual` identifies the terms of `D_s(P)` in degrees s-1 and s
with the duals of P1 and P0. Its actual differential, under these canonical
term coordinates, is exactly `DRR.dualD M.d`, including the integral minus
sign. This is a differential identity, not a determinant-class calculation.

The focused `S3BFiniteComparisonAudit` passed on 2026-10-04 at 03:01:40 UTC.
It prints twelve full interfaces and named axiom closures covering the common
model existence/map, K-projectivity, comparison and homotopy, both
quasi-isomorphisms, transported ambient trace, and negative transpose. Every
closure uses only `propext`, `Classical.choice`, and `Quot.sound`. Exact
source, recursive-input, and artifact hashes are recorded by the focused
receipts. No full build or CI result is claimed.

The two source files preserved as unchecked drafts in a0285de6 are
byte-for-byte the files that subsequently passed these checks. That earlier
snapshot remains a correct historical record of their verification status
at its freeze time.

This gate does not identify G_F geometrically with the dualizing-line-bundle
cohomology model. The actual Ext equation-change, ordering, localization and
gluing bridge remains necessary. It also does not establish canonical
determinant-line transport or its coherence across all choices of geometric
models. Existing S4/compact model comparisons are preserved; their
compatibility with the eventual actual Serre map still needs to be supplied.
The integral codifferent square has a separate bounded source audit in
`S6_CODIFFERENT_SQUARE_AUDIT_2026-10-04.md`.
