# Original first-jet check (2026-10-13)

The exact incoming `ComplexFibreOriginalFirstJetSurjection.lean` from
`3f37eb3517587988db11326f9bbce1fe00daa1ca` passed its focused Lean 4.28 check
unchanged. The companion `Verification/FaltingsOriginalFirstJetAudit.lean`
passed and reports only `propext`, `Classical.choice`, and `Quot.sound` for
all four endpoints. Both checks used the existing 180-second / 6500-MiB
limits; all 47 project prerequisites were retained rather than rebuilt.
This check supersedes the producer's historical “Source-only” status comment.

The accepted map uses the original affine structure-sheaf section ring and
its actual point evaluation and chart derivative. Given a Cartier generator
whose principal ideal is the original evaluation kernel, its derivative is
proved nonzero and every value/derivative pair is represented by an actual
section. No separate nonzero-derivative hypothesis is introduced.

This round does not check the square-ideal kernel, length-two quotient,
ordered-pair family, global insertion coherence, or determinant metric
comparison. Those downstream incoming sources remain separate work.
