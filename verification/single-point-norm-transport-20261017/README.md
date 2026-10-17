# Checked single-point norm transport

Verified 17 October 2026 with Lean 4.28.0. This is focused local compilation and an external axiom/type audit, not a full-branch build or a GitHub CI pass.

## Result and assumptions

The checked source transports a supplied determinant norm through the actual original-Ext complex-point insertion with its geometric point-fibre factor. The fibre function has explicit complex homogeneity and strict positivity away from zero. The construction proves independence of its auxiliary fibre coordinate, the pure-tensor product formula, preservation of the stated determinant norm laws, and up/down inverse cancellation for this same insertion map. It does not assume a desired insertion isometry or choose a determinant-line coordinate.

The starting determinant function and fibre function remain inputs; each theorem retains its explicit norm-law hypotheses. Exactly the actual H0(N) and H1(N) finite-dimensional seeds remain, together with the usual curve, complex rational point, local rank-one, HasExt, and EnoughInjectives assumptions. This is not a construction of a canonical Faltings metric.

## Verification and evidence

The exact checked source and external audit are preserved byte-for-byte. The source's historical "Uncompiled preparation" header is superseded by the successful local compilation and reconciled audit evidence recorded here; no source was changed afterward.

All four setup/build calls exited successfully; the 14 producer output files and 14,260 distinct actual import artifacts were independently rechecked locally. The external audit printed 28 declarations depending only on propext, Classical.choice, and Quot.sound, and four complete types retaining the two seed instances and explicit input norm laws.

The original terminal record reported an offline audit-parser failure because it expected a different presentation of universally quantified premises. It did not report a Lean compilation failure and has been preserved unchanged. Separate additive offline reconciliation accepted the exact already-produced universally quantified types, without recompilation or source changes. CHECKED_SOURCES.json binds the original terminal, successful producer and postcheck, and separate offline acceptance hashes; it does not represent the original terminal as passed.

AXIOM_AUDIT.path-redacted.jsonl preserves the compiler output except that the private absolute prefix in each fileName is removed. Its original and published hashes are recorded; it is explicitly not the byte-identical raw log. AXIOM_AUDIT.json summarizes the 28 axiom reports and four complete type messages. CHECKED_SOURCES.json records the exact 61-source project closure and the 60 unchanged prerequisites verified against the parent Git tree. Compiled artifacts and private control records are not published.

## Remaining gaps

Canonical analytic normalization/Faltings-metric construction, two-point coherence and order independence, smooth Cartier iteration and divisor-presentation independence, the general seed-finiteness theorem, theta descent/comparison, and global arithmetic Riemann–Roch remain unfinished. Same-map inverse cancellation does not settle those global coherence questions. Earlier insertion notes' open single-point norm-transport gap is advanced only to the explicit-input result stated here; their broader analytic and global gaps remain.
