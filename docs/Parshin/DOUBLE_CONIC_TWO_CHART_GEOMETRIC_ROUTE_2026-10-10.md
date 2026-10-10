# Double-conic: a direct two-chart construction (internal proof handoff)

Date: 2026-10-10. Scope: genus-three **thickness** target only. No external
paper is an input. This note contains direct algebraic derivations, **not**
additional kernel-checked theorems. The new Lean source
`DoubleConicSections/JacobianCertificate.lean` addresses the exact
discriminant Bezout identity; its CI evidence must be checked separately.

## 1. Actual already-constructed rings

Let `R` be a commutative ring and `a : R`. On the X-chart write

`A_X = R[z,u,y]/(u² - 1 - z⁴, y² - z + a u).`

The existing `DoubleConicSections.Tower` constructs this via two monic
`AdjoinRoot` extensions and proves a free rank-four basis `1,u,y,uy`
over `R[z]`, plus the defining relations. The Z-chart is the symmetric
ring

`A_Z = R[x,w,v]/(w² - 1 - x⁴, v² - x + a w).`

On the Laurent overlaps, define the coordinate substitutions

```
 x = z⁻¹,    v = y z⁻¹,     w = u z⁻²,
 z = x⁻¹,    y = v x⁻¹,     u = w x⁻².
```

Substitution into both defining relations produces zero:

```
 w²-1-x⁴ = z⁻⁴ (u²-1-z⁴);
 v²-x+a*w = z⁻² (y²-z+a*u).
```

The inverse substitutions give the same identities. Hence the overlapping
coordinate rings are algebraically isomorphic. Construct that equivalence
using **actual localizations** and the existing `liftCoordinates` universal
maps; it is NOT yet implemented as a Lean ring equivalence.

This gives a direct gluing construction of a scheme `C` over
`P¹_R`, with a finite locally free rank-four map: on both standard opens
the coordinate algebra is free over the base polynomial ring. In particular,
this route does NOT require a weighted-Proj API or a pre-assumed stable curve.

## 2. Explicit H0/H1 calculation, no external RR assumption

The overlap changes the four rank-four basis elements diagonally:

```
  1 -> 1,
  y -> z*v,
  u -> z²*w,
  yu -> z³*v*w.
```

Thus the four summands of `f_* O_C` have transition degrees
`0,-1,-2,-3`, respectively. Once the actual sheaf gluing is proved:

`f_* O_C ~= O_P¹ ⊕ O_P¹(-1) ⊕ O_P¹(-2) ⊕ O_P¹(-3).`

For `L=f* O_P¹(1)` the two-affine Cech complex therefore splits into
the elementary Laurent-monomial Cech complexes for
`O_P¹(d), O_P¹(d-1), O_P¹(d-2), O_P¹(d-3)`.

Direct Laurent-monomial counting yields:

```
             H0             H1
  L^0        R              R³
  L^1        R³             R
  L^2        R⁶             0
```

H0(L) has basis `X,Y,Z`; H0(L²) has basis
`X²,XY,XZ,YZ,Z²,U` (replace `XZ` with `Y²` if desired).
These are expected to reproduce the existing `WeightedPetri` actual
quotient and its cokernel `R/(a)`, but the sheaf identifications remain
to be kernel checked.

## 3. A differential trivialization from the explicit Jacobian

Write

`T=2u-4a z³`, `J=8y z³`.

The actual differentiations proved in `DoubleConicSections.Differentials`
give

`T du = J dy` and `dz=2y dy+a du`.

The **new** polynomial certificate proves, with explicit coefficients
`p,q` constructed from `z,u,y,a`,

`1-4a⁴ = (T/2)p + (J/8)q.`

If `2` and `1-4a⁴` are units in R, rescale to obtain
`P T + Q J=1` with `P,Q in A_X` (actual witnesses).

Set `eta_X = P dy + Q du`. Then

```
 dy = T eta_X,  du = J eta_X,  dz = 4yu eta_X.
```

Conversely the last three coefficients define an R-derivation of the
polynomial ring; differentiate the two equations and both return zero.
Its induced `A_X`-linear map from actual Kaehler differentials sends
`eta_X` to 1. Therefore `Omega^1_(A_X/R)` is free on `eta_X`.

Do the symmetric construction on the Z-chart, with sign convention
`eta_Z = -eta'_Z`. Over the common localization the substitutions give

```
  d(x) = -(4*v*w)*eta_Z,
  d(v) = -(2*w-4*a*x³)*eta_Z,
  d(w) = -(8*v*x³)*eta_Z,
  eta_Z = z*eta_X.
```

These identities follow directly from quotient relations and quotient
rule, with NO division by `T` or `J`. The transition agrees with the
degree-one line `L=f* O(1)`; after genuine sheaf gluing this constructs
`Omega^1_(C/R) ~= L`.

For `R=Z_5`, `a=5^m`, the discriminant `1-4a⁴` and 2 are units.
The proposed construction therefore gives an explicit smooth genus-three
family and the genuine Petri cokernel once the formalized gluing is complete.

## 4. Acceptance gates, in dependency order

1. Kernel-check the explicit Jacobian Bezout certificate and its
   standard-axiom audit; record the actual CI run.
2. Construct the two **localized ring equivalences** using
   `liftCoordinates`; verify they are mutually inverse on z,y,u.
3. Use those actual localizations to glue the two affine schemes, the
   rank-four algebra, and the pullback line L.
4. Prove the Cech H0/H1 identifications *from this gluing*, not from
   a supplied cohomology-rank structure.
5. Construct the derivation / Kaehler-differential isomorphisms using
   the explicit Bezout coefficients, verify `eta_Z=z eta_X`, and
   identify `omega ~= L`.
6. Transport global multiplication to the already-proved
   `WeightedPetri.petriCokernelEquiv`; only then assert actual
   geometric cokernel and length.

No general genus-three thickness bound, integral DRR, metric comparison,
global numerical compensation, or completed local-node thickness theorem is
asserted by this note.
