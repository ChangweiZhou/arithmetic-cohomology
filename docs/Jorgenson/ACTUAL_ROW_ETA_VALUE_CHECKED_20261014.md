# Checked actual Kronecker row correction in terms of eta(i)

The original real row-to-complex-row adapter and the actual eta-value
consumer now pass Lean 4.28.0 / Mathlib 8f9d9cff with their ordinary
five-report audit. All reports use only `propext`, `Classical.choice`,
and `Quot.sound`.

`actualRealRowResidual_one_cast` identifies the genuine real discrete
row minus its genuine continuum integral with the independently
constructed complex cotangent row. Its termwise comparison uses the
actual real tsum before complex coercion and the checked continuum
normalization `pi/m`.

`actualSquareKroneckerRemainder_one_eq_eta` then proves

    actualSquareKroneckerRemainder 1
      = -4*pi*log(norm(eta(i))) - pi^2/3.

Here `actualSquareKroneckerRemainder` is twice the sum of the original
positive-index row residuals. Its absolute convergence and uniform
majorant are already checked. The eta expression is obtained from the
independent checked eta/Lambert identity, with the same positive integer
indices. No finite-part or determinant constant is a supplied input.

Ten accepted source families were retained. Only the two named producers
and ordinary audit were compiled, under the unchanged per-source
180-second/6500-MiB caps. Repairs are local: explicit real typing of the
internal sum, arithmetic coercion identities, closure of a reflexive
termwise goal, and the typed positive-index inequality. Public endpoint
statements and imports are preserved. Historical source-only header
text is retained in the exact compiled bytes; this note and the audit
record the new checked scope. Detailed evidence remains local.

The remaining nearby edges are continuity of this original residual
series at one, the original Epstein lattice row decomposition and the
zeta/Gamma finite part. The value above does not alone evaluate the
original spectral determinant or construct the intrinsic sign-line
metric, geometric degeneration, or canonical Quillen isometry.
