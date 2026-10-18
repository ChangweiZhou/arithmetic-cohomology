# S6 handoff: the conditional determinant-class duality interface

Status: the S5C algebraic Picard-class interface is compiled and audited. All 29 local
modules in the full DRR import closure and all 23 listed endpoint/sign axiom checks passed.
Exact-source acceptance is recorded in `verification/drr-algebra/CHECKS.json`.

## Mathematical scope

The base is a Dedekind domain `R`, with fraction field `K`. Every result below is an equality
in `CommRing.Pic R`. The module theorem works for arbitrary finite projectives, including
nonfree ones. It does not construct a canonical determinant-line isomorphism.

The arithmetic-surface target remains

`λπ(L)^12 ≅ O(Δπ) ⊗ <ωπ,ωπ> ⊗ <L,L⊗ωπ^(-1)>^6`.

The discriminant factor and exponent `+6` are unchanged. Neither geometric duality nor
MUM-global nor full Deligne–Riemann–Roch is proved by this algebra layer.

## Import and consume

Import `RequestProject.DRR.ProjectAdapter`.

For actual finite projective two-term complexes `dP : P0 →ₗ[R] P1` and
`dQ : Q0 →ₗ[R] Q1`, construct an actual map

`u : ArithCoh.TwoTermHom (ArithCoh.DRR.dualD dP) dQ`

and prove `hu : ArithCoh.IsQuasiIso u` using the existing project's bijective `H0map` and
`H1map` definition. Then apply

`ArithCoh.DRR.lambdaClass_eq_of_duality_qiso (K := K) u hu`

to obtain `lambdaClass K dQ = lambdaClass K dP`.

For finite projective models `M`, `N`, use `modelLambdaClass_serre M N u hu` with the same
explicit map and quasi-isomorphism proof. Model comparison and model independence already
use S4's `projectiveModel_comparison` and its proved quasi-isomorphism; no new comparison
construction or third quasi-isomorphism predicate is needed.

## Shift and sign, made explicit

Both project model terms sit in cohomological degrees `0,1`. The ordinary reversed dual has
degree-zero term `Dual R P1`, degree-one term `Dual R P0`, and differential

`dualD d φ = -(φ ∘ₗ d)`.

Under the standard convention `(C[1])^i = C^(i+1)`, this is `RHom(P,R)[-1]`, not
`RHom(P,R)[1]`. An input `RHom(P,R) ≃ Q[1]` therefore gives precisely the required map
after shifting both sides by `[-1]`. The historical `Arith/ReversedDual.lean` prose uses
`[1]` for its reversed complex, but its implemented degree reversal and minus sign agree
with this layer. That accepted file has not been changed.

`dualD_int_eq_zRevD` identifies the ordinary integral differential with the existing
`zRevD` by definitional equality. `dualD_matrix_entry` and the non-diagonal integer matrix
fixture test the actual negative transpose. A sign change would fail these tests even
though it would not affect the Picard-class formula.

## What has to come from geometry

S6 must supply the relevant dualizing sheaf, trace, chain map, and proof that its induced
kernel and cokernel maps are bijective. This file does not package the desired geometric
duality conclusion as an extra assumed structure field. The interface merely consumes the
explicit map and its existing mathematical quasi-isomorphism predicate.

Use the ordinary `R`-valued dual. The codifferent is relevant to the later absolute or
Pontryagin comparison and is not inserted into this ordinary Grothendieck-duality input.

## Limits of the class-level conclusion

- Equality in `Pic R` does not fix a canonical identification of the determinant lines.
- It does not recover principal-ideal data or finite arithmetic degrees.
- The `modDet(H0) * modDet(H1)^(-1)` compatibility retains the full cokernel module,
  including torsion, through S4's `H1_equiv`.
- The global Mumford normalization remains an independent open input; its interface is
  not completion of Stage 1.

See `SPARKIE_DRR_ALGEBRA_TAKEOVER_REPORT.md` and the exact-source receipts for verified
status, hashes, and the scope of the build.
