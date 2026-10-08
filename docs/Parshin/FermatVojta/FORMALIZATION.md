# Fermat covers, actual coordinate orders, and coupled Vojta descent

This iteration follows the attached Fermat–Vojta note, preserved as `source.txt`.
Work began after the other chat completed its preceding Roth iteration and
confirmed the handoff at commit `2c288371c33e0009a9cd63a99b7e14eb0614a1b2`.
The shared checkout and existing branch were reused. A later, independent
`PrymCanonicalCover` iteration was coordinated through separate source ownership
and the shared two-process, single-thread compiler pool.

## What is proved

For `p>0`, a uniformizer `π` of the DVR `R`, and a supplied power basis
`1, α, …, α^(p−1)` of an algebra `S/R` with `α^p = a`, write `β = π^N α`. The code proves that the actual algebra generated
by `β` is the diagonally scaled power lattice, rather than assuming its index:

- `R[β] = span_R {π^(Ni) α^i : 0 ≤ i < p}`;
- `S/R[β] ≃ ∏_{i=0}^{p−1} R/(π^(Ni))` as `R`-modules;
- its actual module length is `Np(p−1)/2`;
- for a finite residue field of cardinality `q`, its actual quotient cardinality is
  `q^(Np(p−1)/2)`.

The trace pairing is also computed as a genuine matrix. Scaling row and column
`i` by `π^(Ni)` gives

`disc(1, β, …, β^(p−1)) = π^(Np(p−1)) disc(1, α, …, α^(p−1))`.

This holds for an arbitrary linear trace functional and specializes to
mathlib's `Algebra.trace` and `Algebra.discr`. Under a unit discriminant input,
the scaled determinant's actual DVR valuation is `Np(p−1)`. In the finite-free
order algebra the trace is the order trace; an identification with the
fraction-field trace is a separate arithmetic adapter. One must not silently
use the trace of an infinite `R`-module field extension over the DVR.

With a supplied base-ring root `y_N^p = 1−π^(Np)a`, the code constructs the
actual affine Fermat point `(β,y_N)`, checks its parameter `t_N`, and proves that
its two-coordinate order `R[β,y_N]` equals `R[β]`. Thus the point order has the
same proved length and cardinality. If `S` is also a DVR, the base uniformizer remains irreducible
upstairs, and `α` is a unit, the actual upstairs DVR valuation of `β` is `N`
(the contact in the `x=0` chart).

The local normalized order defect is exactly

`(2/p) log # (S/R[β]) = (p−1)N log q`.

In an unramified degree-`p` local extension the residue size is `q^p`; dividing
`(p−1)N log(q^p)` by the relative degree `p` gives the same value. For `p≥2`, the no-saving
theorem proves, for every `θ < 1` and fixed constant `C`, that a sufficiently
large `N` violates a coefficient-`θ` bound on this actual monogenic order.
It is a theorem for supplied power-basis models of that rank, not an existence
theorem for such local extensions. Translating it to a family of Fermat points
requires the displayed base-ring root for every selected `N`; Hensel-root
existence remains separate.

## Cover geometry and arithmetic comparison

`CoverGeometry` constructs actual affine Fermat points, the map `t=x^n`, and
the coordinate-power tower `F_(nm) → F_n`. Over an algebraically closed field of
characteristic zero, the fiber over `t≠0,1` is proved equivalent to the product
of the two root sets and has cardinality `n²`.

The projective morphism, its scheme-theoretic degree, branch divisors, genus,
Riemann–Hurwitz, bounded-degree point-field lifts, and height functoriality are
not constructed here. The log-canonical identity is the proved additive-group
consequence of supplied divisor pullback and Riemann–Hurwitz identities. The
numerical genus/degree computations are checked consequences, not projective
geometric producers. The affine fiber cardinality alone does not establish
the number-field degree bound.

The finite-place comparison keeps three different quantities separate:

- geometric boundary multiplicity `n`;
- point-field ramification index `e_w`;
- residue degree `f_w`.

They satisfy the supplied contact relation `n s_w = e_w m_v`; there is no
assumption `n=e_w`. From the fundamental equality `Σ_{w|v}e_w f_w=[L:K]`,
the code proves the exact normalized multiplicity-count pullback. From the
tame different formula it independently proves

`relative different cost = N^(1)_base − N^(1)_up`.

A divisor-height decomposition, nonnegative proximity, and a bounded signed
height error then give the untruncated excess bound. Combining these identities
with the relative field-discriminant formula and a bounded excluded-place
correction proves

`N_up + d_up ≤ N^(1)_base + d_base + h_D/n + C_global + C_count/n`.

The weighted sums and their deductions are fully proved; actual number fields,
places, regular models, height functions, the tame different formula, and the
bounded correction at omitted/wild places remain explicit standard inputs.
The correction is not discarded or claimed uniform merely from finiteness of
the omitted set. Wild-prime estimates are not proved by this iteration.

## Conditional Vojta consumer and quantifiers

`FieldVojtaInput` is explicitly a **conjectural** untruncated field-discriminant
Vojta inequality. It is not an asserted theorem or a new axiom. Its application
requires the correct bounded-degree range and points outside an exceptional
set. With that input, log-canonical height functoriality, `h_D ≤ 3H + C_D`, and
the proved comparison, the numerical consumer derives

`(1−3/n−ε)H ≤ N^(1)_base + d_base + C_height + C_D/n + C_Vojta + C_comparison`.

The rational-base variant uses relative base field discriminant zero. The
arithmetic-discriminant variant instead retains its entire signed defect
`d_a−d`; it does not turn an arithmetic Vojta input into field Vojta for free.
The joint arithmetic comparator is recorded as an unresolved closure criterion,
with its hypothesis visible in the theorem statement. It is not produced by
our determinant/trace calculations.

The numerical quantifier proof shows that for each `η>0` there exist a fixed
`n≥4` and `ε>0` with positive descent coefficient and reciprocal at most `1+η`.
The same choice can be restricted to `n=4m`. Therefore the conditional
abc-shaped numerical deduction does not need a constant uniform in every
Fermat exponent: the cover is fixed after `η` is chosen. It does need the
appropriate conjectural inequality and geometric/arithmetic adapters for
that chosen curve. The fixed quartic alone has coefficient `1/4−ε`.

Finite exceptional base parameters can be absorbed into an enlarged constant;
this finite-set numerical theorem does not construct the exceptional set or
prove its finiteness in an arithmetic family.

## What remains unresolved

The critical B3 question is a **global correlated** arithmetic-discriminant
comparison. The local equality at coefficient one rules out a strict uniform
pointwise local saving, but says nothing against cancellation involving other
finite places and archimedean terms. The code gives the exact criterion:
if `d_a−d = R + metric`, a coefficient-`θ` saving is equivalent to
`metric ≤ −(1−θ)R + C`. That criterion is not proved for actual global points.

No unconditional abc theorem, field-Vojta inequality, all-place cancellation,
higher-genus positivity, or wild-prime bound is claimed. The existing genus-three
infrastructure does not by itself establish these point-height bounds. A fixed
Fermat curve's discriminant also does not encode the varying horizontal point.

## Normalization and literature

The local algebra uses rank-`p` normalization. This becomes relative
extension-degree normalization after identifying `S` with an integral order
in a degree-`p` extension `E/K_v`; the arithmetic/field discriminant interpretation
also requires the maximal-order identification `S=O_E`. In the global absolute
convention one divides both matching sides by `[K:Q]`. The
finite-place counting modules explicitly divide by
`baseDegree * relativeDegree`, retaining this distinction.

The comparison follows the combined counting/discriminant organization in
[Vojta's author-hosted CIME notes, Proposition 31.2](https://math.berkeley.edu/~vojta/cime/cime.pdf).
[A more general abc conjecture, Lemma 3.5 and Theorem 3.1](https://arxiv.org/abs/math/9806171)
provides the earlier covering context. Theorem 3.1 is an implication between
conjectures, not an unconditional proof of the Vojta inequality. The geometric
ramification of a cover cannot be substituted for the ramification of a lifted
point's number field; the unramified Kummer example already demonstrates the
distinction. Earlier draft assertions concerning arithmetic discriminants and
nonnegative Green energies are not imported as established results.

## Lean files

All implementation declarations are in `ArithCoh.Parshin.FermatVojta`.

| Module | Checked content |
|---|---|
| `CoverGeometry` | Actual affine fibers/tower; conditional divisor and degree identities |
| `OrderLattice` | Actual generated order, quotient equivalence, length, cardinality |
| `TraceDiscriminant` | Actual trace-matrix scaling and discriminant valuation |
| `LocalModel` | Actual Fermat point and two-coordinate order |
| `Obstruction` | Exact normalized defect, local obstruction, global cancellation criterion |
| `LocalNormalization` | Actual DVR contact, point-order defect equality, and monogenic-order no-saving |
| `CoupledCounting` | Weighted different/truncated-count identities |
| `ContactCounting` | Contact pullback and standard coupled comparison |
| `Descent` | Conditional Vojta descent with every constant and defect |
| `Quantifiers` | Fixed-cover parameter choice and finite exceptional-set absorption |
| `Results` | Composition from standard contact/counting inputs to conditional descent |

`RequestProject/Parshin/FermatVojta.lean` imports the implementation.
`KernelAudit` exhaustively checks every declaration originating in these modules,
including private/generated declarations, and its transitive axioms. Only
`propext`, `Classical.choice`, and `Quot.sound` are allowed. Verification receipts
are recorded in `CHECKS.md` and `verification.json` after the frozen full build.
