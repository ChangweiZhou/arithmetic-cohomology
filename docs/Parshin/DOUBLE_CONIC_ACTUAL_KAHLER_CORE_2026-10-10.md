# Internal double-conic Kähler checkpoint — 2026-10-10

Scope: the **genus-3 thickness** test family, and no broader target:
`W <= 3*(D_thick+delta_F)+O(1)`.  This checkpoint is solely
a geometric producer and does **not** prove that global inequality.

## The actual p-adic chart

`A_m = Z_5[z,u,y]/(u^2 - 1 - z^4, y^2 - z + 5^m*u)`, `m > 0`.

This is not a surrogate presentation: `DoubleConicSections.Chart`
is built by the existing two monic `AdjoinRoot` quotients. Previous
Lean producers established free rank-four affine coordinate modules,
the defining polynomial equations, the actual derivation relations,
and the explicit Jacobian Bézout identity.

## Kernel-proved in this clean branch

`DoubleConicSections.KaehlerFrame.lean` instantiates the *genuine*
`Mathlib.KaehlerDifferential R (Chart R a)` and its universal
`KaehlerDifferential.D`. Given explicit scalar inverses of
2 and `1-4*a^4`, the previously proved actual Jacobian
Bézout certificate produces a unique `eta` in the **actual**
Kähler module with

```text
 d(y) = (2u - 4az^3) eta
 d(u) = 8yz^3 eta
 d(z) = 4yu eta.
```

`z5_kaehler_frame_unique` specializes this to `a=5^m`, `m>0`,
without any supplied inverse or smoothness hypothesis.
`kaehler_candidate_satisfies` identifies the explicitly constructed
candidate `P*d(y)+Q*d(u)`.

**Independent focused CI:** 
https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38077646020

- Result: SUCCESS, 3563 Lake jobs.
- `KaehlerFrameAudit.lean` prints the recursive axioms for all three
  new theorem declarations.
- Exactly the standard foundational axioms: `propext`,
  `Classical.choice`, `Quot.sound`.
- No `sorry`, new axiom, hidden structure field, or appeal to a
  geometric identity not actually constructed.
- This is a dependency-closure build, not an independently certified
  full-repository build.

## Separate experimental reciprocal construction

The existing *experimental* branch
`codex/double-conic-actual-kahler-20261010` contains genuine
square-zero elements
```text
 z_eps=(z,4yu), u_eps=(u,8yz^3), y_eps=(y,2u-4az^3).
```
The actual first-order root equations are checked by
https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38077761537
(3564 jobs, standard axioms only).  The nested `AdjoinRoot`
universal properties construct an actual R-algebra hom
`Chart R a →ₐ[R] TrivSqZeroExt (Chart R a) (Chart R a)`,
checked by
https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38078077812
(3567 jobs, standard axioms only).

**Not yet accepted:** identifying the first projection of that
homomorphism with the identity on the ENTIRE chart, extracting the
second projection as an actual R-derivation with a verified Leibniz
rule, and proving `Omega^1_(A/R) ≃ A`. Those are tracked separately
on the experimental branch and must pass their own kernel checks.

## Acceptance gates for the next genuine advance

1. First component of the constructed square-zero algebra map is
   proved to be the identity on the whole nested `AdjoinRoot` tower,
   using actual polynomial and monic quotient universal properties.
2. The second component is built as an actual R-derivation `A→A`
   with the three stated coordinate values.
3. Use the universal property of the **actual** Kähler module to
   produce its reciprocal map `Omega→A` and prove `Omega ≃ A`.
4. Only then perform actual *localized* ring gluing across the X/Z
   overlap to build the global smooth family and the sheaf
   isomorphism `omega≈O(1)`.
5. Only after a genuine H0/H1 computation and identification of
   canonical multiplication may the geometric Petri cokernel
   `Z_5/(5^m)` be asserted. Node thickness and archimedean
   arithmetic remain separate, unresolved requirements.

No claim in this report is an end-to-end arithmetic BMY theorem.
