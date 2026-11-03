# Wentworth §3 — genuine geometric normal-trace cutoff independence

## Concrete mathematical step

The original compact complex-fibre construction extends the smooth scalar
in a coordinate chart using a compactly supported cutoff, with the
cutoff chosen around either a smaller or larger closed disk. Earlier
source proved equality of the **boundary value** trace at the smaller
circle. That does not by itself imply equality of normal derivatives.

The new proof compares the two original chart extensions as **germs**:
for every angular point of the smaller circle, both extensions agree
on a neighborhood with the *same original smooth scalar*. Composing
with the actual complex Cartesian map and logarithmic polar coordinates
preserves local eventual equality. Their Fréchet derivatives in the
log-radius direction therefore agree, and the original periodic-trace
construction places this equality in the true probability-Haar L²
circle Hilbert space.

The exact resulting equalities are, for smaller radius a ≤ b,

    longitudinalTrace_a(u_a) = longitudinalTrace_a(u_b),
    roundDiskNormalTrace_a(u_a) = roundDiskNormalTrace_a(u_b),
    (exp a) · (−normalTrace_a(u_a))
      = (exp a) · (−normalTrace_a(u_b)).

The last expression is the **actual original geometric exterior
scaled normal**, not a model Fourier boundary operator. These
identities require original smoothness and pointwise reality, but
**not harmonicity**, self-adjointness or an elliptic estimate.

## Transport now uses intrinsic physical-circle cutoffs

The prior Wronskian/decaying-mode producer established, for original
smooth real harmonic exterior u, the component transport formula

    R_{n,L}(u_b,a) = exp(−|n|(b−a)) R_{n,L}(u_b,b),

where the same outer cutoff u_b was used at both circles. This
iteration proves the equality R_{n,L}(u_a,a)=R_{n,L}(u_b,a).
Consequently the formula now holds with a geometrically intrinsic
cutoff at **each** physical circle:

    R_{n,L}(u_a,a) = exp(−|n|(b−a)) R_{n,L}(u_b,b).

The real cosine and sine test cases are both covered for all n∈ℤ.

## Remaining geometric analytic bottleneck

Cutoff independence removes an artificial coordinate ambiguity, but
does not control the size of the **outer** Robin/normal trace uniformly
in the boundary datum. The next needed geometric estimate is a Sobolev
or energy bound on the outer normal for original harmonic exterior
fields, with constants depending only on a fixed collar. After
combining this with exponential Fourier damping and true two-sided
Parseval, one can seek a bounded/regularizing extension of
Q_geom = Lambda_ext − |D| and the missing minimal graph-core
comparison needed for Robin self-adjointness.

## Verification status

Three source-level Lean theorem modules and a focused recursive
`#print axioms` audit have been drafted. No `sorry`, `admit` or new
axioms were introduced. Their imports and mathematical dependency
path were reviewed, but there is **no local Lean/lake executable**
and no pinned Mathlib build or axiom output. These declarations
are *uncompiled candidates*; do not mark them kernel-checked.
GitHub Actions minutes remain unused.