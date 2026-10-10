# Double-conic derivation frame: internal Lean checkpoint (2026-10-10)

## Scope

**Only** the genus-three thickness target
`W <= 3*(D_thick + delta_F) + O(1)`, and its double-conic geometric
regression. No external theorems were imported as a shortcut, and
nothing in this checkpoint proves a global arithmetic inequality.

The existing actual X=1 ring `DoubleConicSections.Chart R a` was
constructed as a tower of two monic AdjoinRoot algebras:

```text
A = R[z,u,y] / (u^2 - 1 - z^4, y^2 - z + a*u).
```

## New precise theorem chain

1. `JacobianCertificate.chart_discriminant_bezout` constructs actual
   coefficients `p,q : A` with
   `1-4*a^4 = (u-2*a*z^3)*p + (y*z^3)*q`.
   No geometric property is postulated.

2. `JacobianTransition.chart_derivation_transition_cross` proves
   the overlap multiplier identity for EVERY actual R-derivation
   to ANY compatible A-module, not just a symbolic differential.

3. `JacobianFrame.chart_jacobian_unit_of_scalar_inverses` converts
   explicit scalar inverses for 2 and `1-4*a^4` to actual
   Jacobian witnesses `P*T+Q*J=1`, where
   `T=2*u-4*a*z^3`, `J=8*y*z^3`.

4. `JacobianFrame.chart_derivation_one_coefficient` derives
   `existsUnique eta : M` with
   `D y=T*eta`, `D u=J*eta`, `D z=4*y*u*eta`
   for every target module and every actual R-derivation.
   Existence and uniqueness are proved, not fields in a structure.

5. `OverlapRelations.overlap_universal_coordinate_certificate`
   quantifies over EVERY commutative target ring and proves:
   whenever `z*x=1` and the original curve equations hold,
   `v=y*x`, `w=u*x^2` satisfy
   `w^2=1+x^4`, `v^2=x-a*w`, and the reverse substitutions
   recover z,y,u.  The actual `Chart` corollaries are separately
   checked.

6. `JacobianFiveAdic.five_not_dvd_discriminant` proves from integer
   arithmetic that `5` does not divide `1-4*5^(4*m)` for m>0.
   The repository's previously proved `integer_unit` criterion
   yields `z5_discriminant_unit` in the REAL p-adic integer ring
   `PadicInt 5`, and `z5_chart_jacobian_bezout` provides the
   actual coefficients for parameter `a=5^m`.
   `z5_chart_derivation_one_coefficient` is the named final
   specialization, combining the preceding theorem producers
   without remaining scalar-inverse inputs.

## Verification

- First checked baseline Jacobian/transition CI:
  https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38070611455
  — 3522 successful jobs, standard axioms only.
- Repaired derivation-frame CI:
  https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38073391721
  — 3524 successful jobs, standard axioms only.
- P-adic integer certificate CI:
  https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38073784470
  — 3563 successful jobs; the audit prints axioms for every originating
  named theorem (propext, Classical.choice, Quot.sound only).
- Final p-adic derivation theorem CI:
  https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38074096575
  — **SUCCESS, 3563 Lake jobs**. The composite theorem
  `z5_chart_derivation_one_coefficient` is kernel-checked and its
  `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
  This is a focused build, not a full-repository build.

The initial frame CI did fail on four Lean rewrite/tactic mistakes.
These were corrected, and the later passing logs are preserved; the
failed commit is not presented as successful.

## Exact remaining obligations

**L1. Actual Kahler module free on eta.** The theorem gives the unique
coefficient for derivations already supplied, but an arbitrary eta has
not yet been shown to come from a derivation. Construct the reciprocal
tangent derivation on the monic tower or identify the actual Kahler
module with the presented quotient
`A^2 / A*(J,-T)`. The latter is abstractly free when `P*T+Q*J=1`;
the identification with the actual Kahler module is indispensable.

**L2. Actual localized ring equivalence.** Instantiate the universal
overlap certificate using the canonical inverses in
`A_X[z^-1]` and `A_Z[x^-1]`. Construct the two algebra homomorphisms
using the already proved `liftCoordinates`; prove inverse on z,y,u
and on the localization unit, obtaining an actual `AlgEquiv`.

**L3. Glue actual affine schemes.** Use L2 to glue a finite flat
rank-four cover of `P^1_R`, as an actual scheme/family, not a record
with assumed good properties.

**L4. Construct global line and sections.** Use the actual chart
transition to glue the Kahler/dualizing line with the pullback
`O_{P^1}(1)`. Compute H0,H1 via the two-chart Cech complex and
transport actual symmetric square multiplication to the existing
`IterationTwentyOne.WeightedPetri` map. Only then assert
`coker(Petri)=Z5/(5^m)` for this **geometric** curve.

**L5. Global arithmetic thickness.** Actual normalized node
completions, the other bad primes including 2, and archimedean
metrics remain separate. No arbitrary record of scalar degrees
substitutes for them.

Next kernel acceptance target: L1 and/or L2. Do not declare
L3–L5 established before their actual geometric producers exist.
