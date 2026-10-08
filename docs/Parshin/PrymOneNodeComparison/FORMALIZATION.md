# One-node induced kernel to corrected determinant: measured comparison

This iteration reviews both October 7 assessments against local checkpoint
`20179fd8bb55f2d625c9fc55d7befe16712f9b6e`. Their distinction between the
verified induced kernel profile and an unconstructed geometric Quillen
comparison is correct. Subjective scores are not mathematical conclusions.

## Constructed objects and exact results

All lines below are actual nonzero fractional ideals over a number field,
with a log metric at every infinite place. Write C for the supplied corrected
line, E for source determinant, H for induced kernel determinant, Q for the
induced quotient determinant and F for the chosen target determinant.

We construct, rather than assign degrees to, three comparison lines:

- J = E tensor (H tensor Q)^dual (exact-sequence/lattice comparison).
- R = F tensor Q^dual (target versus induced quotient).
- A = C tensor (F^756 tensor E^(-24))^dual (complete corrected comparison).

The exact arithmetic identity is

```
deg(C)/756 = 61/63 deg(F) - 2/63 deg(H)
            + 2/63 (deg(R)-deg(J)) + deg(A)/756.
```

For C equal to the repository's correctedLine, the existing individual
Quillen/L2/H1 comparisons imply a derived identity

```
deg(A) = -63 (fullPacketRemainder + averagedRRError
              + 12 cohomologicalBudgetCorrection).
```

Those individual comparisons remain explicit inputs. This theorem neither
asserts A is trivial nor bounds its degree. The line construction retains
its actual fractional ideal; the identity does not compute its local indices.

The corrected Petri cost of an actual nonzero section also satisfies

```
combinedPetriCost = (9/7) kernelArithmeticCost + (2/7) D0 - (12/7) D1,
```

provided the supplied discriminant degree is D0+D1. The product formula
and existing actual Petri comparison yield this equality; no Petri isometry
or global upper estimate is presumed.

## Local coefficients and the sign convention

Define cost_v(C) = -logMetric_v(C)/756, the archimedean convention of
arithmetic degree. The exact identity becomes

```
cost_v(C) = (2/63) logMetric_v(H) + residual_v,
residual_v = -(61/63) logMetric_v(F)
             -(2/63)(logMetric_v(R)-logMetric_v(J))
             -logMetric_v(A)/756.
```

If the induced kernel has the established profile 44 log L + O(1), and
if the *remaining* actual metrics have residual a L + b log L + O(1),
then the complete cost has the derived expansion

```
cost_v(C) = a L + (b+88/63) log L + O(1).
```

Its normalized slope is a. If a>0, the complete local cost tends to +infinity.
Thus the kernel profile by itself determines no favorable linear slope.
The +88/63 term is for the negative-log arithmetic cost, not for the norm
of the kernel; the two conventions must not be interchanged.

The residual expansion is an explicit hypothesis, NOT a newly proved
analytic torsion asymptotic. The module does not yet identify H's supplied
number-field line metric with the actual plumbing Gram construction. The
upstream kernel profile applies after that realization is supplied.

## Descent factors and all places

A simultaneous genuine reframe of E and H preserves the degree of A and J.
A simultaneous metric shift of E and H cancels identically in the full local
cost. These universal statements include a common t^24 factor whenever it
is an admissible nonzero frame change; it supplies no additional saving.

The exact all-place identity retains both finite mass and multiplicities:

```
deg(C)/756 = -log(absNorm(C.lattice))/756
             + sum_v mult(v) cost_v(C).
```

No boundedness or sign of the finite term is asserted.

Finally, genuinely changing C's metric by an arbitrary real s changes the
local cost by -s/756 while leaving E,H,Q untouched. This demonstrates that
the supplied kernel data underdetermine the corrected metric. It is NOT a
counterexample among actual geometric Quillen metrics: their construction
would remove the freedom to choose s arbitrarily.

## Remaining mathematical task

This iteration makes the exact comparison and its missing coefficients
reviewable. It does not meet the stronger target of constructing the actual
one-node Quillen family and calculating its complete residual asymptotic.
Needed next: actual determinant-of-cohomology and stable-cover extensions,
analytic torsion with the correct normalization, local H1/index realization,
and their identification with A,J,R. A global upper estimate remains absent.

No general genus-three BMY, conductor bound, ABC or FLT is obtained here.
Verification receipt: verification.json (focused build and exhaustive kernel
and transitive axiom audit; not a new full-repository build).

Verification completed: focused target passed (3,572 build jobs with cache
reuse), all 43 declarations across the three implementation modules checked,
including generated declarations. Transitive axioms: propext, Quot.sound,
Classical.choice only. All five owned Lean source hashes stayed unchanged
through the final receipt run. Static scan passed across 1,521 current Lean
files. This is not a new full-repository build claim. Sources remain local;
this iteration made no commit or push.
