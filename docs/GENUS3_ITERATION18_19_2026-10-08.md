# Genus-three iterations XVIII–XIX: actual coordinate algebra, K4 certificates, and the delta-only gate

Entry points: `RequestProject.Parshin.IterationEighteen` and
`RequestProject.Parshin.IterationNineteen`.
Namespaces: `ArithCoh.Parshin.IterationEighteen` and
`ArithCoh.Parshin.IterationNineteen`.

The supplied ZIPs are archived byte for byte under
`docs/Parshin/sources/iteration-eighteen` and `iteration-nineteen`, with SHA256 manifests.
Their Python receipts are source diagnostics, not Lean certificates. The supplied
scripts were not executed: one writes to `/mnt/data`, the other overwrites its receipt.
A separate untrusted rational generator produced the small generic K4 Jacobian
certificate and integral lift remainders. Every resulting identity is checked by
Lean's kernel; no generator output is accepted as an axiom.

## XVIII: producers

- `LowDegreeQuotient.homogeneous_multiple_low_coeff` proves that a multiple of
  a homogeneous degree-d relation has no coefficients below d over **any
  commutative ring**, including rings with zero divisors.
  `low_degree_quotient_injective` proves injectivity of the actual principal
  quotient on every homogeneous component n < d.
- `symmetricQuadraticSubmodule` is the actual degree-two part of
  `SymmetricAlgebra R (Fin 3 → R)`, via Mathlib's basis polynomial isomorphism.
  `quartic_petri_injective` proves that its actual multiplication into the
  quartic coordinate quotient is injective. No averaging by 1/2 occurs.
- `QuadraticCoordinates` exhaustively classifies all degree-two monomials,
  constructs a linear equivalence from R^6 to the entire quadratic polynomial
  module, and computes the actual six product coefficients. The representing
  `integralPetriMatrix` is proved to be the identity, with determinant 1.
  `PetriBasis` constructs the rank-six symmetric-algebra basis and the actual
  rank-six multiplication-image basis, and proves compatibility with products.
  `K4Petri` specializes these constructions to the actual new K4 quartic.
- `K4Quartic` defines the actual symmetric quartic
  `XYZ(X+Y+Z)+7(X^4+Y^4+Z^4)`, proves its actual polynomial derivatives, and
  classifies every characteristic-seven homogeneous critical point over every
  extension field. It proves six actual residual derivative/Hessian certificates
  and nonzero mod-49 equation values.
- `K4Smooth.k4_affine_certificate` is a universal integer identity
  `A F + B F_x + C F_y = 50479188256` with 37 multiplier terms in total.
  Symmetry and scaling yield `k4_projective_no_critical` over every
  characteristic-zero field. This is the actual Jacobian test, not an assumed
  smoothness flag.
- `JetCotangent` generalizes XVI's actual localization argument to every prime
  and every two-variable integer polynomial with zero residue and nonzero
  mod-p^2 jet. `K4Local.k4_six_localized_cotangent` produces
  `F ∈ m \ m^2` in all six actual translated ambient local rings.
  `K4Padic.k4_all_padic_lift_orders` proves valuation 1 for **every actual
  7-adic lift** in all six residual classes, using universal integer identities.
- `K4Incidence.node_line_incidence` proves that exactly the two corresponding
  lines vanish at each actual residual point, and identifies the six-point
  incidence list with the six K4 edges. Distinctness is certified.
- `K4Graph` constructs a Poisson solution for the actual six-edge incidence
  Laplacian. The proved resistance is l/2 between distinct vertices. For every
  common edge length l > 0 and every reference vertex:
  `tau=5l/16`, `theta=6l`, `lambdaExpression=75l/112`,
  `epsilonExpression=11l/6`, `phiExpression=17l/48`.
  The finite profile with index zero is `-l/336`, and its factor-21 value is
  `-l/16`. A bouquet expression with the **same** boundary mass and index has
  positive profile. `K4Integrals` checks the actual polynomial derivative
  integrals 1/3 and 1/12 and their sum 5/16, without numerical quadrature.

Here lambda/epsilon/phi are precisely the defined Cinkir/Zhang expressions.
Their identification with canonical admissible metric-graph invariants, and
with actual arithmetic Gross–Schoen contributions of a scheme, are **not**
newly proved by those expression computations.

## XVIII: exact conditional ledgers

`petri_noether_ledger` and `gross_schoen_noether_ledger` prove the two proposed
eliminations, retaining the complete archimedean term. The modular-form,
Noether, and Gross–Schoen identities are named hypotheses, not new axioms.
The two `*_strict_iff` theorems verify that the proposed closing estimates are
restatements of the target. `finite_ledger_does_not_force_sign` constructs
opposite signs with identical finite data when archimedean data are free.
This is a diagnostic obstruction, not a counterexample about genuine heights.

## XIX: producers and the acceptance gate

`PlaneQuartic.pencil_homogeneous`, `pencil_petri_injective`, and
`pencilIntegralQuadraticEquiv` instantiate the real coordinate-algebra
multiplication on the entire old pencil over any commutative ring.
`fixed_char_two_quadratic_injective` is an explicit characteristic-two
regression for t=10031.

`MonicCharts.quarticInFirst` is the actual equation considered as a monic
polynomial in the first coordinate, with arbitrary t,y,z. Evaluation is proved
compatible with the actual homogeneous equation. Its actual `AdjoinRoot`
principal quotient has a finite free integral basis, is flat over its
coefficient ring, and has exactly four basis vectors when that ring is
nontrivial. Taking a polynomial coefficient ring gives the algebra of the
corresponding affine chart. These are ring/module results; the identification
of all charts with an actual glued projective scheme is still separate.

`DeltaThreshold.exp_one_rational` and `exp_quarter_rational` use the real
exponential's finite-series error bound. They imply rigorously
`log 10 > 9/4`, `log 3 > 1`, `log 2 > 1/2`.
`delta_free_budget_lt` proves the exact bound **for every real t ≥ 10000**:

```
18 log t - 6 log c - 4 log(candidate t) + 12 log(2π) < -118,
c = 3/(1024*10^12).
```

The quoted decimal threshold -131.196... is not used.
`actual_patch_delta_only_bound` reuses XVII's actual holomorphic branches,
finite graph measures, integrability, area calculation and Gram estimate,
plus XVI's exact fourteen-node logarithmic ledger, to prove
`W - 3D < -118 - delta` under explicitly named compact-Hodge,
integral-Hodge-height, stable-boundary, and arithmetic-Noether comparisons.
`delta_only_acceptance` adds only the numerical premise `-118 < delta`.
It does **not** assert that this premise has been proved for Faltings delta.

`GramExtension` proves positivity of the actual patch Gram. A complementary
measure with integrable residue products produces a genuine additional
integral Gram; the total matrix is proved to equal integration over the sum
of the two measures. Spectral determinant monotonicity preserves the strict
patch lower bound. `complementary_measure_delta_gate` consequently eliminates
an assumed determinant comparison once this integral model is identified
with the true compact-Hodge Gram.

## Open geometric/analytic interfaces

The code does not silently promote coordinate-ring computations to adjunction
or projective global-section computations. In particular, proving
`pi_*omega = R^3`, `pi_*omega^2 = R^6`, and identifying their natural Petri map
with these actual coordinate maps still requires the relative projective
cohomology and dualizing-sheaf realization.

Neither the six-node K4 family nor the fourteen-node fixed quartic has a newly
constructed regular stable `ProjectiveSpectrum` arithmetic scheme here.
The localized cotangent and actual p-adic value certificates do not themselves
prove regular ambient dimension, quotient regularity, stable flat gluing, or
identify the actual boundary line with the node ledger.

The true compact Hodge integral/frame identification, instantiated arithmetic
Noether theorem in the stated metric normalization, and an independent
single-curve delta certificate remain open. No Wilms/de Jong/Faltings theorem
is introduced as an axiom. No unconditional single-curve inequality or general
M3/BMY/ABC conclusion is asserted.

## Verification

The adjacent focused log and JSON record the exact build, declaration audit,
recursive axiom audit, forbidden-token scan, compiler hashes, and unchanged
RequestProject source closure. The audits include private and generated
declarations from all 13 XVIII and all 4 XIX producer modules. Only
`propext`, `Classical.choice`, and `Quot.sound` are permitted.

Frozen-source gate passed: **17 producer modules, 302 declarations**,
**3,569 focused Lake jobs**, **83 RequestProject source files** in the unchanged
SHA256 closure. Both exhaustive origin-module audits passed; the only recursive
axioms were `propext`, `Classical.choice`, and `Quot.sound`. The source scan
reported no forbidden-token findings. This was a focused build, not a full
repository build.
