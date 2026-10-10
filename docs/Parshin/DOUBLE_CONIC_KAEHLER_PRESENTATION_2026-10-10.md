# Internal proof checkpoint: actual double-conic Kähler comparison

2026-10-10. Scope: genus-three thickness target only. No external
inequalities, outside mathematical papers, black-box geometric theorems,
or conditional BMY producer used.

## Repository and verification

Branch: `codex/double-conic-kahler-presentation-20261010`.

Accepted focused CI for full source closure:
https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38086798884
**PASS: 3,565 Lake jobs**. Direct GitHub Actions job logs list:
- `JacobianPresentation.lean` compiled;
- `KaehlerFrame.lean` compiled;
- `KaehlerPresentationMap.lean` compiled;
- `JacobianPresentationAudit.lean` compiled, which prints the recursive
  axioms of nine new main declarations.

Only `propext`, `Classical.choice`, and `Quot.sound` (or subsets)
occur in the audited theorems. The build was a focused build, not
a new full-repository Lake build. Earlier attempts on this branch failed
because of the spelling of `Z5` and Lean's explicit product smul
elaboration; both were corrected with no change to the mathematics.
Those failures are retained in the Actions history.

## Genuine definitions

The base `R` is a commutative ring, `a : R`, and the actual chart
`A = DoubleConicSections.Chart R a` is a tower of two monic AdjoinRoot
quotients with equations

  `u² = 1+z⁴`, `y² = z-a*u`.

Set `T = 2*u-4*a*z³` and `J = 8*y*z³`.
The previous kernel-checked modules construct `P,Q : A` with
`P*T + Q*J = 1` when scalar inverses of 2 and `1-4*a⁴` are given.
For the actual p-adic family `a=5^m`, m>0, the inverses are themselves
proved to exist in `PadicInt 5`, not assumed.

### I. Exact Jacobian presentation

The new `jacobianPairMap T J : A×A →ₗ[A] A` sends
`(x,y) ↦ T*x + J*y`.
Theorems `jacobianPairMap_kernel` and
`jacobianPairMap_surjective` prove

  `ker(jacobianPairMap T J) = A · (J,-T)`

and its surjectivity using `(P*b,Q*b)`. The key identity when
`T*x+J*y=0` is

  `(x,y)=(Q*x-P*y)·(J,-T)`.

No domain or freeness assumption on A is required.

`jacobianPresentedEquiv` now proves the actual linear equivalence

  `(A² / A·(J,-T)) ≃ₗ[A] A`.

The actual chart and `PadicInt 5` specializations are
`chart_jacobian_presented_free` and
`z5_jacobian_presented_free`.

### II. Actual universal Kähler differential

The file `KaehlerFrame.lean` uses
`KaehlerDifferential.D R A`, not a placeholder. For any P,Q
satisfying the already proved Bezout identity it *defines*
the actual differential

  `theta=P·D(y)+Q·D(u) ∈ Ω[A/R]`

and proves

  `D(y)=T·theta`,
  `D(u)=J·theta`,
  `D(z)=4*y*u·theta`.

The theorem is `chartKaehlerFrame_coordinates`; these are genuine
equalities in the universal Kähler module. The map
`presentedToChartKaehler` is an A-linear map from the above quotient
to the actual differential module, constructed from this theta.
No bijectivity claim is made.

Independently, `KaehlerPresentationMap.lean` constructs the
canonical map

  `A² / A·(J,-T) →ₗ[A] Ω[A/R]`

by sending `(r,s)` to `r·D(y)+s·D(u)`. The proof
`chartUniversalPairMap_relation` uses the actual differentiated
AdjoinRoot relations to show that `J·D(y)-T·D(u)=0`. The kernel
inclusion `chartUniversalPairMap_relation_span_le_kernel`
supplies the needed well-definedness to `Submodule.liftQ`.
This is the actual `chartPresentedToKaehlerCanonical`.

## Proof boundary: missing, not assumed

The final map
  `A²/A(J,-T) → Ω[A/R]`
is not yet proved an equivalence. The equality of a candidate
presentation and the *real* Kähler differential is the next producer,
not an input field or a declaration named `True`.

The route to the missing reverse direction is explicit. The proposed
R-derivation is the tangent vector field

  `δ(z)=4*y*u`, `δ(y)=T`, `δ(u)=J`.

It annihilates both actual defining equations directly:

  `δ(u²-1-z⁴)=2u·J-4z³·(4yu)=0`;

  `δ(y²-z+a*u)=2y·T-4yu+a·J=0`.

**Do not declare δ constructed in Lean solely from these two algebraic
equalities.** An actual derivation on the iterated AdjoinRoot quotient
still needs to be constructed, e.g. using its universal polynomial
quotient, a square-zero extension, or the conormal exact presentation.
This δ would give a left inverse to the canonical map and so help prove
injectivity. Surjectivity separately requires the actual generation
of the chart ring by z,u,y (and consequently differential generation)
or an exact conormal-sequence construction.

Only after both directions are proved should one state

  `Ω[A/R] ≃ₗ[A] A`.

Further open gates: actual overlap localization AlgEquiv, glue the
two affine schemes and their omega frames, compute actual global
cohomology and Petri cokernel, then identify geometric node thickness
at all primes. All of these remain separate from the general
genus-three thickness inequality.
