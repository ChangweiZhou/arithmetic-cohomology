# Finite Hermitian acyclic determinant transport

2026-10-06 UTC. Separate branch `iteration-11-sparkie-internal-dolbeault-determinant`,
starting from the exact checked S6 commit
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

This checkpoint proves the finite acyclic determinant mechanism, including actual
orthogonal diagonal complexes. It is not completion of the full finite harmonic
tranche or construction of geometric analytic torsion.

## Actual line and map

`DetLine n m V W` is the genuine tensor product
`(⋀[ℂ]^n V) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^m W)`.
`detCoordinate` is constructed using the universal property of the exterior
power. Its inverse sends a scalar to that scalar times the top wedge of the
given cochain basis. `detLineCoordinate` similarly gives an explicit equivalence
for the tensor/dual line.

For orthonormal cochain bases, `detLineNorm` is the ordinary complex norm of
these actual coordinates. Positivity, zero detection, the triangle inequality,
scalar homogeneity and the pure-tensor product formula are proved.
`detLineNorm_basis_independent` proves that changing either orthonormal cochain
basis preserves this norm, using the unit modulus of the corresponding
change-of-basis determinants.

For an actual linear equivalence `d : V ≃ₗ[ℂ] W`, regarded as the differential
of an acyclic two-term complex, `acyclicContraction d` is precisely

    x ⊗ φ ↦ φ ((exteriorPower.map n d.toLinearMap) x).

`acyclicTrivialization` proves this contraction is an equivalence. Its underlying
map does not depend on the bases used to prove invertibility. The coefficient
`differentialDeterminant` is computed from the given differential; it is not
supplied as a separate torsion parameter.

`transportedAcyclicNorm` evaluates the existing cochain determinant norm on the
inverse image under this actual equivalence. For orthonormal `e,f` indexed by
`Fin 1`, and the actual equality `d (e 0) = s • f 0`,
`transportedAcyclicNorm_rankOne` proves both

    acyclicTrivialization (e ⊗ f⁻¹) = s,
    transportedAcyclicNorm 1 = ‖s‖⁻¹.

The inverse-image theorem explicitly gives `s⁻¹ • (e ⊗ f⁻¹)`. Thus the inverse
norm factor is derived from the differential and the original Hermitian cochain
metrics, rather than imposed as a structure field.

## Orthogonal blocks and conventions

`diagonalDifferential` is an actual invertible linear map on
`EuclideanSpace ℂ (Fin n)`, with proved action `e_i ↦ s_i e_i` in its standard
orthonormal basis. Its matrix is proved diagonal and its determinant is proved
to be `∏ i, s_i`. Applying the preceding actual line-map theorem gives

    transported norm of 1 = (∏ i, ‖s_i‖)⁻¹.

For positive real entries `lam i`, `spectralDifferential` is the actual map with
entries `sqrt (lam i)`. `transportedAcyclicNorm_spectral` and its separate
squared-norm theorem prove

    norm of 1 = (∏ i, sqrt (lam i))⁻¹,
    squared norm of 1 = (∏ i, lam i)⁻¹.

Every `Fin n` index is one complex block. Repeated eigenvalue entries are counted
once for each distinct complex index, so multiplicity is explicit. The code
does not reinterpret a Hermitian norm factor as a real Gaussian-volume factor.
No arithmetic embedding weights are inserted here: these are statements for
one complex Hermitian complex. A later arithmetic aggregation must specify its
embedding index convention and weights, as well as the actual comparison maps.

Checked regressions cover `s=1`, the nonunit positive scalar `s=2`, every unit
complex phase (including `s=i`), and the actual two-block differential `(2,3)`.
The latter has determinant `6` and transported unit norm `1/6`.

## Verification

Lean 4.28.0 and Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`
are reused unchanged. Four implementation modules and two named-audit modules
have successful guarded focused checks:

- `DeterminantLine`
- `AcyclicTransport`
- `ScalarRegressions`
- `OrthogonalBlocks`
- `FiniteAcyclicAudit`
- `FiniteBlocksAudit`

All current source, recursive project/configuration input, artifact, receipt and
log hashes were independently reconciled before this checkpoint. The
[verification manifest](../verification/FINITE_HERMITIAN_ACYCLIC_2026-10-06.json)
records the six exact tuples and their guarded-run evidence. The two audit
outputs contain the declaration types and **24 named axiom closures**; every
closure is limited to `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorryAx` or custom axiom in those closures. No full-repository build was run or
is claimed.

## Remaining boundaries

Determinant factorization for a general finite complex with harmonic part,
compatibility with successive block elimination, and explicit arithmetic
embedding aggregation remain subsequent finite obligations. The separately
drafted finite harmonic adapter is excluded from this accepted cohort.

Literal Dolbeault forms and currents, geometric adjoints and closed-range
theorems, the integral/analytic comparison, spectral cutoffs of that geometric
operator, heat/zeta regularization and the Quillen comparison remain downstream.
The positive diagonal calculation does not establish any of those analytic
inputs. In particular it is not an ordinary convergence claim for an infinite
product.

All accepted S6, CUBE/MUM and theta definitions are unchanged. This checkpoint
introduces no replacement arithmetic cohomology, arbitrary torsion scalar,
assumed Quillen comparison or DRR-forcing normalization. Nothing is merged into
main.
