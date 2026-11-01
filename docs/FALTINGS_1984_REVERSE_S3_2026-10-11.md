# Faltings 1984 reverse formalization — §3 conditional endpoints

Date: 2026-10-11. Existing branch: `codex/faltings-branch`.
**Policy:** only conditional backwards theorems; never stall the reverse
sweep on an unconstructed earlier analytic/geometric input.
Nothing was merged. New files are WIP source, not Lean-verified: there
is no Lean executable in this runtime and no CI was run.

## §4 -> §3 dependency, now reduced

Faltings Theorem 3 (arithmetic RR, §4) uses *two* distinct previous
results from §3:
- Theorem 1(iii): the determinant-of-cohomology point-insertion
  isometry (horizontal Euler characteristic increment).
- Theorem 2: a large-degree section-ball volume lower bound for the
  **effectivity corollary** after RR, NOT for the identity of RR itself.

Do not conflate the determinant metric, point-fibre Green norm and
unit-ball volume with a free numerical pairing.

## New conditional §3 theorems and exact assumptions

**(1) `DeterminantFrameReverse.lean`**

Define the complex determinant-frame norm explicitly:
```
Norm_D(z) = |z| exp(P_G(D)) / |frame(D)|.
T_(D,p)(z) = frame(D+p) / frame(D) * z.
```
Here `P_G(D)` is the EXISTING verified repeated-point Green
potential in `RepeatedPointGreenMetric`, with diagonal regular
part `rho(p)` and off-diagonal `log G(p,q)`.
The source proves (not assumes)
```
Norm_(D+p)(T_(D,p)(z)) = Norm_D(z) * exp(fibreLog(D,p)).
```
The assumptions are exactly symmetric G, a finite rho, and a nonzero
complex coordinate `frame(D)`. The code additionally proves
positivity, point-order commuting of the COMPLEX framed maps,
invariance under nonzero coordinate changes, and compatibility with
constant metric scaling under the independent curve-chi shift
`chi(D+p)=chi(D)+1`.

The unproved geometric step is to identify the original
`DRR.Divisor.arithmeticInsertion` maps, complex determinant
coordinates, and actual residue metric with these framed scalars.
No target isometry or Riemann-Roch conclusion is assumed.

**(2) `DeterminantFrameUniquenessReverse.lean`**

Every effective finite divisor is produced from a list of point
occurrences; repeated points are allowed and adjacent swaps give the
same divisor. For an OTHER candidate homogeneous line norm respecting
the insertion rule, its values on every finite effective divisor are
shown equal to the explicitly constructed norm times a *single*
normalization at the empty divisor. This is the uniqueness direction
of conditional Theorem 1 (not a postulated uniqueness premise).

**(3) `Section3VolumeReverse.lean`**

The conditional preceding input to Faltings Theorem 2 is the
TWO-SCALE smoothing estimate for the same positive Haar volume V_d:
```
-log V_d <= E(n) d^2 + C(n) d    (d>=1, any n),
for every eta>0 some n has E(n)<=eta.
```
The Lean proof chooses n with E(n)<=epsilon/2, then a degree threshold
large enough to absorb C(n)d. It DEDUCES
```
for all epsilon>0, eventually V_d >= exp(-epsilon*d^2).
```
The theorem never assumes the eventual bound, an o(d^2) limit,
or the final RR formula. Producing E(n), C(n) from Faltings's theta/
Green smoothed evaluation determinant, and identifying V_d with
the source's Haar unit-ball volume, are now the explicit earlier gates.

## Next reverse frontier: §2, not more §3 Green numerics

The preceding §2 inputs should be treated CONDITIONALLY for the next
sweep: the Arakelov divisor group and principal relation, symmetric
finite/infinite intersection, Green metric on O(D), residue metric on
omega, and base-degree normalization. The next §2 conditional theorem
should derive presentation-independence and the symmetric arithmetic
intersection/adjunction expressions required by Theorem 1 and RR
from *local finite intersection lengths plus archimedean Green
products and the number-field product formula*.

Reuse `FormalArakelovDivisor`, `FiniteCartierIntersection`,
`FiniteCartierIntersectionAdditivity`,
`ArakelovPrincipalProductFormula`,
`ArakelovFractionalLineDegree`, and
`Mumford/SurfaceCartierIntersection`. Their actual global gluing
to original geometry remains a separately exposed hypothesis.
Do not repeat already accepted local intersection arithmetic.

## Source checks and verification status

The three new Lean files are source-committed without `sorry`,
`admit`, or declared custom axioms, but are **NOT COMPILED**.
Use separately (not a broad umbrella build):
```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/DeterminantFrameReverse.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/DeterminantFrameUniquenessReverse.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/Section3VolumeReverse.lean
```
After focused typechecking, kernel-audit each published endpoint.
A successful source creation/commit is not a Lean proof receipt.
