# DRR iteration 2 — positive degree-one operator spectrum

**Integrated verification update (2026-10-10):** These sources now pass the full Lean 4.28.0 build and originating-declaration kernel/axiom audit on local main. Receipts are in `verification/main-integration-20261010-round2/`. Draft-status statements below describe the branch handoff before integration; geometric heat-semigroup, operator-trace and Quillen comparison limitations remain.

Date: 2026-10-10
Branch: `codex/drr-spectral-determinant-line-bridge-20261010`
Based on: `main` at `3bb71859cf82a801c7d6595b9e25213f6393621e`

**Status: DRAFT Lean source, not compiled.** A mathematically derived result and a
source-level proof are not evidence of Lean kernel verification. No generated
proof code in this iteration has a compiler or `#print axioms` receipt.

> **Correction (third iteration, 2026-10-10):** This file's section C correctly
> shows that degree-zero compact resolvent alone does not imply finite
> harmonic H¹. However the project had *already* proved compactness of the
> genuine adjoint graph and finite-dimensional weak H¹, with focused Lean
> checks recorded in `docs/DRR_ACTUAL_ADJOINT_FINITE_H1_2026-10-09.md`.
> Those endpoints were mistakenly overlooked when this note was written.
> Do **not** treat weak harmonic finite-dimensionality as an open theorem.
> The new remaining spectral goal is the full degree-one basis and heat
> semigroup; see `docs/DRR/THIRD_ITERATION_FULL_DEGREE_ONE_2026-10-10.md`.
>
## A. Exact new mathematical conclusion

Let `T = dbar` be the closed original integrated operator
`complexFibreIntegratedDbarOperator` from E to F. The already constructed
degree-zero compact resolvent is `R=(1+T* T)^(-1)` and has a Hilbert
basis `B_i` with eigenvalues `mu_i`, `0 < Re(mu_i) <= 1`.
The eigenvalues are genuinely real and the actual domain-sensitive equation
`T* T B_i = lambda_i B_i` has been proved, where
`lambda_i = (Re mu_i)^(-1)-1`.

For every `mu_i != 1`, strict positivity gives `lambda_i>0`. Define

```text
w_i := T(B_i)
u_i := (sqrt lambda_i)^(-1) w_i .
```

The original formal adjointness identity yields

```text
<w_i,w_j>_F
    = <T* T B_i,B_j>_E
    = lambda_i <B_i,B_j>_E
    = lambda_i * delta_ij.
```

Hence `(u_i)` is orthonormal. The earlier graph-core density theorem says

```text
closure span {D(S B_i) : mu_i != 1} = range(D).
```

Because `D(S B_i) = mu_i T(B_i)` and `mu_i != 0`, and because
normalizing by `sqrt lambda_i` is invertible, the normalized `u_i`
have closure of span equal to the *actual closed* `range(D)=range(T)`.
Regarded as elements of the range, they therefore give a `HilbertBasis`
of the positive-degree-one image, via Mathlib's `HilbertBasis.mk`.
No spectral basis or heat equality is supplied as an assumption.

## B. Proposed Lean dependency order and proof endpoints

1. `ComplexFibreIntegratedPositiveOneSpan.lean`
   - `complexFibreIntegratedNonfixedBasis_derivative_eq_smul_dbar`
   - `complexFibreIntegratedNonfixedDbarBasis_span_closure`
2. `ComplexFibreIntegratedPositiveOneGram.lean`
   - `complexFibreIntegratedDbarBasis_inner`
   - `complexFibreIntegratedNonfixedDbarBasis_inner_zero`
3. `ComplexFibreIntegratedPositiveOneOrthonormal.lean`
   - `complexFibreIntegratedNonfixedBasis_laplacian_pos`
   - `complexFibreIntegratedDbarBasis_norm_sq`
   - `complexFibreIntegratedNormalizedOneVector_orthonormal`
   - `complexFibreIntegratedNormalizedOneVector_span_closure`
4. `ComplexFibreIntegratedPositiveOneRangeBasis.lean`
   - `complexFibreIntegratedPositiveOneRangeVector_map_span`
   - `complexFibreIntegratedPositiveOneRangeVector_span_closure`
   - `complexFibreIntegratedPositiveOneRangeHilbertBasis`

**Compile in this order.** Each producer imports the previous one.
A failure in a predecessor invalidates downstream status. Reuse only the
actual `LinearPMap` operator, its adjoint and its graph-domain witnesses.
Do not replace it with a bounded or abstract spectral surrogate.

Focused checks to run on pinned Lean 4.28.0 / Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`:

```sh
lake build RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpan
lake build RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneGram
lake build RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneOrthonormal
lake build RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneRangeBasis
lake build RequestProject.Archimedean.ConstructedSpectralMetricCandidate
```

Possible elaboration-level fixes: `Subtype.ext` for different proofs of
domain membership, `Complex.smul_re`, `Real.sqrt_pos` and the
`Submodule.map_span` / `Subtype.dense_iff` bridge. These are places
to check, *not* reasons to weaken the theorem or add an axiom.
Audit source tokens and `#print axioms` for the new endpoints.
No whole-project build or successful compiler run is claimed.

## B2. Exact positive heat and Dirichlet series reindexing

The further draft producer
`ComplexFibreIntegratedPositiveOneSpectralSums.lean`
defines the exact equivalence

```text
{ i : I // mu_i != 1 }  ≃  PositiveIndex(lambda)
```

by `lambda_i = 0 iff mu_i=1`. Therefore the proposed actual positive
degree-one range Hilbert basis and the accepted degree-zero spectral
zeta have precisely matching multiplicity indices, yielding

```text
sum_(mu_i != 1) exp(-t lambda_i)
  = sum_(lambda_i != 0) exp(-t lambda_i)

sum_(mu_i != 1) lambda_i^(-s)
  = sum_(lambda_i != 0) lambda_i^(-s).
```

These are exact reindexing identities, not conditional continuation
theorems. The right-hand positive trace and Dirichlet series already
have summability/continuation from the accepted degree-zero stream.
The remaining analytic theorem must still identify the original
degree-one unbounded heat semigroup and its positive spectral trace
with the series on the left. A matching index set alone is not a
heat-operator construction.

The suggested focused entry point is now

```sh
python3 scripts/check_drr_positive_one.py
```

It invokes the `ComplexFibreIntegratedPositiveOneAudit` Lake target and
records source/config hashes and diagnostic evidence, while retaining a
separate manual review of the printed logical dependencies.

## C. Fundamental independence of harmonic H1

This positive-spectrum result does **not** prove finite-dimensional
`ker(T*)`, or an all-degree-one heat trace. That gap is not merely a
missing rewrite lemma.

Concrete functional-analytic counterexample: let
`E=l²(N_{>=1})`, let `T0:E -> E` be the unbounded diagonal operator
`(T0 x)_n=n x_n` with its natural weighted domain, and let
`F=E ⊕ l²(N)`. Set `T x=(T0 x,0)`.
Then T is closed, densely defined, has closed range `E⊕0`,
and `(1+T*T)^(-1)` is diagonal with eigenvalues
`(1+n²)^(-1)`, hence compact, with a summable positive heat trace
for every t>0. Its positive degree-one spectrum is isometric to
the degree-zero positive spectrum, just as above.
Nevertheless `ker(T*)=0⊕l²(N)` is infinite-dimensional.

Thus **degree-zero compact resolvent, the closed-range theorem and
positive spectral equivalence alone cannot prove finite harmonic H1**.
The degree-one *full* heat trace is not trace-class in this example
because it contains infinitely many zero modes. In the actual compact
Riemann surface, the missing finite harmonic result must instead come
from genuine geometric ellipticity/compactness in degree one, or an
independent proved Hodge/coherent comparison. An extra field or
hypothesis asserting that fact is not a closure.

## D. Next substantive, disjoint proof fronts

**Degree-one positive trace and zeta**: the new `HilbertBasis` of
`range(T)` allows one to construct the positive degree-one Laplacian
as a diagonal operator with eigenvalues `lambda_i>0`, and its trace as
`sum_i exp(-t lambda_i)`, equal index-by-index to the already
constructed degree-zero *positive* trace. The remaining work is
identifying that diagonal operator with the original unbounded
`T T*` including domains, and proving the heat operator is the
genuine geometric one. Do not call a definition by the same eigenvalues
an operator-identification theorem.

**Harmonic cohomology / GAGA**: prove finite-dimensionality and the
smooth/coherent equivalence for the actual harmonic complement,
including canonical integral S6 determinant transport and torsion;
the proposed positive spectral result does not yield these.

**Arithmetic Mumford**: construct `lambda(O)^12 ->
<omega,omega> ⊗ O(Delta)` as an actual generic and integral
comparison, verify thickness/residue-degree discriminant orders,
and prove the normalizing scalar is a unit. Relative DRR for finite
signed horizontal presentations is already implemented.
The Weierstrass free-line fixture and conditional rigidity do not
solve MUM-global for all lci arithmetic surfaces.

**Quillen/Bott-Chern**: identify the constructed positive spectral
determinant with the correct Quillen factor on the *actual*
cohomological determinant line and establish metric variation and
normalization. The separate `ConstructedSpectralMetricCandidate`
is explicitly only a scalar on the model line `ℂ`; its apparent
anomaly equality is definitional and not the geometric theorem.

## Acceptance criteria

- Pinned-source focused Lean checks finish successfully, with source and
  import closure hashes and empty diagnostic logs.
- New theorem `#print axioms` reports contain only `propext`,
  `Classical.choice`, `Quot.sound` or subsets.
- No `sorry`, `admit`, new unproved axiom, or geometric assumptions
  added to make a proof compile.
- Existing accepted results and main branch remain unchanged until
  verification and integration.
- Positively spectral, harmonic, GAGA, Mumford and Quillen conclusions
  are reported as separate proof obligations.
