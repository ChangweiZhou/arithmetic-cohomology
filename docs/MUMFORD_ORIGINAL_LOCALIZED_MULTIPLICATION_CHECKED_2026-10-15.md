# Original height-one multiplication and local exterior norm: checked scope

Date: 2026-10-15. Branch: `codex/mumford-branch`.
Preceding verified publication: [`af59799a9305287ede3006b691c850c782f06155`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/af59799a9305287ede3006b691c850c782f06155).

## Accepted construction

The actual localized Cartier algebra is B_v = R_v tensor_{O_K} Gamma(E,O_E).
The actual coefficient modules are B_v tensor_B P and B_v tensor_B T. Their
invertibility is derived from the original invertible geometric section modules.
`originalOmegaLocalizedMultiplication` extends the original geometric
B-linear multiplication, with the exact pure-tensor formula. The two literal
native H0-to-local-module equivalences use the existing tensor cancellation;
no replacement coefficient module, product law, or comparison scalar is chosen.

`originalOmegaLocalPositiveNormExterior` applies the checked local positive norm
to that multiplication and the finite-free algebra basis derived from the
original Cartier divisor. Its orientation is T/P to P/B, with the contravariant
dual on the denominator line. `originalOmegaLocalPositiveNormExterior_eq_localRatio`
checks the named wrapper against that same local ratio.

## Verification and provenance

Five exact producers passed focused checks. The three ordinary audits contain
5, 7, and 1 reports, respectively, all restricted to `propext`,
`Classical.choice`, and `Quot.sound`. No whole-branch or CI build is claimed.
The algebra-module base-change source changes only a stale lifecycle sentence.
The insertion core is an exact extraction of the original two declarations.
The geometric localized-multiplication block and exterior-norm declaration
retain the original mathematical statements and proof bodies.

The wrapper producer completed with exit 0 and its imported theorem passed the
ordinary axiom audit. Its preserved compiler log also contains a caught
library-suggestion indexing panic during module export. This caveat is retained;
the recorded wall time is not a measurement of proof conversion. No compiler
metadata policy, heartbeat limit, or validation guard was changed.

Two broad files are explicitly uncompiled compatibility facades. They retain
original imports and all unmoved declarations, and re-export the focused owners
atomically to prevent duplicate declaration names. Their presence does not
extend focused validation to the broad facade import closures.

## Remaining boundary

This packet does not prove the original Q2/Q1 and P/B determinant-ideal norm
square, canonical reference normalization, cross-prime compatibility, global
descent, intrinsic presentation independence, Mumford-13, or metric comparison.
Later locally accepted lattice/reference milestones are not included here.
The failed public coefficient-one, actual typed norm-square, and direct
P/T K-reference-lattice wrapper attempts are excluded. Their failures remain
part of the local verification record and are not represented as success.
