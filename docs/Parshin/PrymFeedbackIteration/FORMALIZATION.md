# Pell and common-cover feedback iteration

The user's requested wait was respected. Mathematical and exact Python audits
were read-only until the independently verified GitHub push
`43d0d15ae4145f807fbe2b13319980753cc7835e`. The new Lean work then started on
the canonical `codex/parshin-ramification` checkout, in two separately owned
packages. Earlier validation receipts and mathematical sources were preserved.

## Unconditional new Lean results

`RequestProject.Parshin.PrymDoubleConicPell` proves the following.

* The actual critical polynomial factors in `Polynomial ℤ` as
  `p(T) = (2T-1) R(T)`, with `natDegree R = 12`.
* An explicit integral Bernstein identity proves
  `5085276642893043/256 ≤ R(T) ≤ 131769647919104` on `[0,1/2]`.
  Continuity, eventual nonvanishing, or a proposed polynomial growth bound
  are not premises.
* A new norm **+1** Pell sequence, beginning `(v,u)=(1,0)`, is positive in
  its denominator, primitive, and divergent. It is distinct from the
  existing `Transition.pell`, which has norm **−1**.
* Its parameter `T=u²/v²` tends to `1/2` and satisfies
  `T-1/2=-1/(2v²)`. The defined parameter length is exactly
  `L=2 log v+log 2` and is positive.
* For the actual degree-26 homogeneous section coordinate,
  `P_h(u,v)=-v²⁴R(T)`. Every sequence term has a negative, nonzero integer
  boundary coordinate. Two explicit logarithmic bounds prove
  `log|P_h|=24 log v+O(1)` for **all** terms.
* For every positive-index Pell parameter, the actual complex affine
  plane-pencil equation and its first partials cannot simultaneously vanish.
  The two infinity charts have corresponding Jacobian certificates.

The normalization package proves a reusable theorem over **any field**:
a simple polynomial root prevents that polynomial from becoming a square
in `RatFunc`. Integral closure forces a hypothetical rational square root
to be polynomial, whose square has derivative zero at its roots.

For the actual nodal substitution `x=z-1, y=mz`, it proves

```
2q²-f = z²(A4(m)z²+A3(m)z+A2(m)),
A2 = 4m²-5m-4,
A3 = -m³-4m²+3m+4,
A4 = m⁴-m-1,
D = -15m⁶+28m⁵+26m⁴-16m³-27m²-12m.
```

`D(0)=0`, `D'(0)=-12`, and an explicit integral polynomial Bezout identity
proves its separability and squarefreeness. Its degree is six. The quadratic
is irreducible both over `RatFunc K` and in `K[m][z]` for every characteristic-zero
field `K`; primitivity and Gauss descent are proved. Explicit scalar inverse
chart equations are also proved. The central affine singular point is uniquely
`(-1,0)`, its Hessian determinant is `-89/4`, and the parameter coefficient is
nonzero. These are algebraic certificates, not a formal construction of a
projective normalization, its genus, or its Hodge cohomology.

## The Pell slope is still conditional

`conditional_pell_closure` uses independent inputs for:

1. The normalized finite Hodge section degree compared with the coordinate `v³`.
2. The actual stable boundary section degree compared with `P_h(u,v)`.
3. The **unsquared** determinant log norm `N=(1/2)log L+O(1)`.
4. Actual Faltings delta `delta=(11/9)L-6log L+O(1)`.
5. Numerical arithmetic Noether for the same finite and infinite section.

It derives the boundary coefficient 24 from the proved polynomial, and proves
exact cancellation of the secondary `log L` terms. Consequently it derives
`W=(86/9)log v+O(1)` and `W/D → 43/108`. A final `W` or ratio estimate is never
an input. The ratio differs from the integer-tail ratio `5/13`.

The integer-tail `InfinityTail` and natural-integer `Specialization` cannot
be instantiated on this rational path. A rational fixed-model realization,
plumbing-coordinate comparison, actual differential/frame comparison and
analytic delta realization remain outstanding. The formulas in
[de Jong, (1.4) and (1.6)](https://arxiv.org/pdf/1511.06567) were checked as
research guidance; they are not introduced as axioms or claimed as newly
formalized analytic theorems.

## Common-cover graph certificates and their remaining bridge

`PrymCoverDiagnostics.TripodNetwork` constructs the actual explicit incidence
network with 112 vertices and 192 edges: 64 rational centers and 48 genus-one
tail vertices. It proves valences, connectivity, cycle rank 81, weighted genus
129 and the finite Laplacian energy identity. `DirichletBlocks` proves general
star Poisson response formulas and the required small matrix inverse identities.

For the displayed Fourier expressions, `ClosedFormula` and `TripodCertificate`
prove an exact rational reduction and an explicit sum-of-squares bound,

```
tripodClosedDefect(a,b,c) ≤ -(1244/43)(a+b+c),   a,b,c>0.
```

Equal lengths attain that coefficient. `ChainCertificate` proves the analogous
two-edge rational expression and its stronger `-1664/43` coefficient.
`DoubleCoverDiagnostic` uses the existing solved parallel-edge Poisson problem
and proves a positive closed defect `76 ell/45`, warning against an arbitrary
harmonic-cover monotonicity claim.

**Lean has not yet assembled the complete character Green kernel for the
112-vertex network or identified its admissible epsilon integral with
`tripodClosedEpsilon`.** The closed expression inequality is an unconditional
algebraic theorem, but the theorem about the actual graph invariant still needs
that bridge. Its further transfer to intrinsic Arakelov/Quillen metrics is
another task. No global height estimate follows from the graph certificate.

The accompanying `graphs/` research notes give written, not Lean-certified,
derivations for all compact-type genus-three graphs and the full K4 and
four-edge banana cones. Exact Python computations test all 41 non-smooth stable
genus-three graph types at nine positive rational length vectors each. The 369
negative outcomes are evidence, not an all-length/all-strata theorem.

## Obstruction retained from the feedback

[Flapan's genus-three Kodaira fibrations](https://arxiv.org/abs/1709.03164)
rule out requiring nonpositive degree of `3λ-δ` on every complete test curve.
This does not refute a point inequality over a fixed number field. A statement
with varying fields additionally needs number-field descent and a fixed
integral boundary model with uniform vertical bounds; merely restricting the
set of bad primes does not bound node thickness.

The common degree-64 cover and its individually indexed character sectors also
require the pointed/split level data or an explicit descent treatment used in
the research setup. Neither a global genus-three inequality nor any distant
application is claimed by this iteration.

## Verification

The focused `lake build RequestProject.Parshin.PrymFeedbackAudit` completed
successfully with 3469 jobs. Its independent audit selected all 394 declarations,
including private and generated declarations, in the thirteen implementation
modules. Every selected declaration was kernel checked, and its transitive
axiom dependency set was exactly `propext`, `Quot.sound`, `Classical.choice`.
The two entry points and audit make sixteen new Lean files in total.

The combined ordinary `lake --no-cache build` also passed with 9456 jobs.
All 1430 Lean sources and three configuration files were byte-identical before
and after that build. Both the common-cover and feedback kernel audit pass
markers occur in its log. Cache reuse is part of the ordinary build; this is
not a clean-from-scratch recompilation claim.

`verification.json` binds the final focused receipt, the combined build receipt
and every owned source hash. `kernel-and-types.log` preserves the selected
endpoint types and exhaustive module audit. The combined tree fingerprint is
also recorded in `../PrymCoverResearch/CHECKS.json`. Existing historical
validation manifests are not rewritten.
