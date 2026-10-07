# Parshin and arithmetic cohomology integration handoff

Status: collaboration handoff, not a merge or a completed comparison theorem.

## Pins and ownership

Prepared against arithmetic predecessor `d0b5a44f6c9ea8d86be2ebb833ade986f17e572a`
on `iteration-11-sparkie-internal-dolbeault-determinant`, tree
`2e61dc68a713420460df2571d0ed0d0c6559f581`. Main remains
`2777471f40eb178f82870062970658610d6c4ed6`. This handoff accompanies the additive graded checkpoint. Its producer
and twenty-query audit genuinely passed and have verified private
preservation. Integration must pin the containing commit after publication;
no future commit hash is assumed here.

Read-only ref/commit/dependency observations at 2026-10-07 19:44 UTC pin
Parshin `codex/parshin-ramification` to full head
`80348b2e7ba913a30bfb75cb2990091c82a51bc6`, tree
`5539bcee84f3a15c8a480f6710552aa8925cb262`, parent
`58d02298b6d424a2e73909914977911cf9d4be03`. Its `lean-toolchain` is
`leanprover/lean4:v4.28.0`; `lake-manifest.json` pins mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, matching arithmetic.
This summarizes verified metadata and dependency files; full source,
a full build and combined compatibility have not been verified.

Arithmetic owns the S6 determinant/Serre interfaces and the analytic
Dolbeault foundations. Parshin owns the actual coefficient-sheaf,
Prym and Riemann–Roch constructions. Preserve each branch's ownership:
this handoff authorizes no overwrite, merge, or update to main.

## First integration target: one actual coefficient sheaf

Start with ONE explicit coefficient-sheaf adapter before attempting the
63-piece aggregation. Supply the actual number field, arithmetic curve,
coefficient sheaf and local-rank-one proof. Identify the concrete cohomology
objects and maps used by Parshin with the supplied S6 models. Prove the
comparison for that sheaf, then show the adapter's functorial behavior and
extend it to the larger aggregation. A coincident Euler characteristic,
norm formula or abstract one-dimensional-line isomorphism does not provide
the required identification of determinant maps.

The shared target is equality of the actual determinant transports after
specified source/target identifications. Write out tensor order, inverse-dual
conventions in degree one, and the Koszul factor `(-1)^(r*q)` when factors
are reordered. The sign must survive into the equality of maps; a norm
identity alone cannot certify it.

## Finite Hermitian interface

`RequestProject/FiniteHermitian/CohomologyDeterminant.lean` exposes
`ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv` and
`ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv_inverse_norm`.
Their assumptions are finite-dimensional complex inner-product spaces
`V`, `W` and an actual complex-linear map `d : V →ₗ[ℂ] W`.
The transport has type
`DetLine (p+r) (q+r) V W ≃ₗ[ℂ] DetLine p q (H0 d) (W ⧸ LinearMap.range d)`,
with bases of `H0 d`, `H1 d`, `A d`, `B d` of sizes `p`, `q`, `r`, `r`.
The target is the actual kernel and full cokernel; harmonic representatives
are connected by the proved quotient comparison.

The inverse-norm theorem additionally takes orthonormal bases of those four
spaces and of `V`, `W`. It proves the norm of the inverse transport equals
`‖differentialDeterminant eA.toBasis eB.toBasis (dA d)‖⁻¹` times the
cohomology determinant norm. Apply it only after constructing the actual
finite-dimensional comparison; it supplies no finite-dimensionality or
analytic-to-algebraic cohomology theorem for an arbitrary section complex.

## S6 interface at its accepted head

S6 is pinned at `e1af08190c8834e0d0b8c28a7532f9c060ae628b`.
All paths below are under `RequestProject/SerreLambda/`.

- `ArithmeticSerreCanonical.lean`: `SERRE_lambda` compares the
  `arithmeticLambdaLine` of the supplied sheaf with its arithmetic Serre
  target. Supply the number field, LCI arithmetic curve, sheaf and
  `LocallyRankOne` proof; keep these objects explicit in the adapter.
- `ArithmeticSerreModelDeterminant.lean`:
  `arithmeticSerreLambdaOnModels` exposes transport on supplied models.
- `ArithmeticSerreGeometricModelDeterminant.lean`:
  `arithmeticSerreLambdaGeometricOnModels_eq` identifies the recomputed
  geometric map with that model transport as actual linear equivalences.
- `IntegralModelDeterminant.lean`: `modelDeterminantComparison_unique`
  supplies the model-comparison uniqueness endpoint.
- `P1CanonicalSerreLambdaNormalization.lean`:
  `p1CanonicalSerreLambda_harmonic_normalization` applies for every integer
  twist `n`, including `n = -1`; do not omit that edge case.

## Analytic interface and remaining gates

`RequestProject/Archimedean/ComplexFibreGlobalScalarDolbeault.lean`,
`ComplexFibre01Coefficients.lean`, and
`ComplexFibreGradedScalarDolbeault.lean` use the actual complex rational-point
topology and `hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)`.
They provide scalar degree zero to one, coefficient extraction on actual
chart targets, and the standard `CochainComplex (ModuleCat ℂ) ℕ`.
The degree-one map uses literal derivative/wedge expressions on coefficient
representatives; its genuine anti-complex `(0,2)` form carrier vanishes in
complex dimension one. Slots of degree at least three are explicit zero
modules, not newly constructed intrinsic higher-degree bundles.

Explicitly unfinished: the 63-root coefficient extensions; line-valued
Dolbeault differentials and analytic/algebraic cohomology comparison;
graded-S6 Hermitian comparison; Quillen/Hodge realization; Deligne pairing;
individual Deligne–Riemann–Roch metric/error maps; and a global cost bound.
The scalar result supplies none of these. Global section topology,
continuity and a current complex also remain unconstructed here.

Before any separately approved merge: pin both complete commits and all
dependencies; review conflicts and imports while preserving existing
leaves; implement and check the single-sheaf adapter; run a combined clean
build; inspect the exact public types and ordered named axiom closures for
all integration endpoints; verify the determinant map equality with its
explicit tensor/sign convention. Record remaining assumptions and failures
as such. This checkpoint is not a full-project or combined-build claim.
