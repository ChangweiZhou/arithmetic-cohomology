# Actual exterior scalar-form energy on the original complex fibre

Source context: Wentworth (2008), §3, Lemma 3.3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. The exterior Green sign requires the actual nonnegative energy on the complement of the removed disk. This development constructs that original geometric energy and identifies it with total energy minus the literal coordinate-disk integral.

## Original geometric inputs

The input is an actual smooth projective complex fibre, its existing finite smooth frame partition P, an explicit positive smooth area density A with its proved coordinate Jacobian law, and an original coherent smooth scalar (0,1)-form. A remains explicit; no canonical probability-area identification is assumed. The coordinate region is any compact B contained in the target of an actual original frame chart. Closed disks of any center and radius are a proved specialization when contained in that target.

## Constructed density and proved localization

The original coefficient alpha transforms by the conjugate coordinate derivative. Therefore |alpha|² and A transform by the same squared absolute Jacobian. Their quotient is proved chart-independent, glued through the already constructed canonical unit-line/scalar equivalence, and proved to be an actual globally smooth scalar with nonnegative real value.

Its genuine global area integral equals the original finite-partition form-energy pairing. The restriction of the actual global area integral to any measurable set is proved to be its supported chart sum. On a set contained in one original chart, the proved coordinate change-of-variables theorem and P.sum_one collapse this sum to that single unpartitioned chart. Compact inverse-chart images are proved Borel, giving the actual coordinate-disk formula.

Applying this formula to the constructed form-energy density cancels A. The integral on the complement of the original chart image of B is exactly the total original form energy minus the unpartitioned integral of |alpha|² on B. Its real part is nonnegative because it is the integral of the constructed pointwise nonnegative density. No Green-positive operator or equality of energies is supplied as a premise.

## Dependency provenance

Twenty exact accepted Faltings sources are imported from commit 586ead567d27db9322593d064acff2a576aa984f. Sixteen were absent on the Wentworth branch. Four existing scalar-Dolbeault/Wirtinger sources differ solely by one trailing newline, aligning their exact bytes with their accepted proof artifacts; no declaration changes. The receipt records these distinctions, exact source hashes, original published blob identifiers, and matched artifact families. All other project inputs are unchanged. The held global smooth Green/Q-decomposition closure is excluded.

## Scope and remaining bridge

This proves genuine exterior form-energy localization and positivity on the original geometric carrier. The boundary-flux Green formula still needs the already checked closed-surface smooth scalar Green identity, its exact chart Laplacian normalization, and the disk Green identity to be attached through compatible smooth coordinate restrictions. Constructing a global smooth extension of a general exterior harmonic field and the actual punctured-surface DtN operator remain further geometric obligations. Bosonization determinant asymptotics and DRR are not claimed.

## Verification

Focused local checks use pinned Lean 4.28.0 / Mathlib 8f9d9cff, one compiler process, 6500 MB and 180 seconds per source, with default heartbeats. The accompanying source-bound receipt and direct audits report the exact checked scope. No whole-repository build or hosted CI is claimed.
