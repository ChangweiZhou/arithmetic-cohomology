# All rational parameters of the frozen double-conic pencil

Source: `source.md`, copied from `g3_all_rational_extension_2026-10-07.md`.
This iteration works in the existing canonical checkout and unified branch.

## Results and proof scope

The central theorem is `RationalPencilInputs.uniform_bound` in
`RequestProject/Parshin/PrymAllRational/Results.lean`. For the frozen pencil,
it derives constants independent of the primitive rational specialization:

\[
|9W-2D-38H|\le C_{\rm corr},\qquad W\le\tfrac73D+C_*.
\]

The height is `H = log sqrt(u²+v²)`; the finite quantity `D` is the full stable
nodal boundary mass normalized by the stable-reduction field degree.
`RationalPencilInputs.prym_bounds` gives the corrected normalized Prym bound
`Cbar <= (17/18) D + (7/12) Cstar` and the normalized raw corrected degree
bound `rawDegree <= 714 D + 441 Cstar`, conditional on their separate exact
RR identities.

This is a theorem about deductions from specified standard realizations,
not a completed construction of the arithmetic family. In particular, the
inputs do not contain the final W inequality or global analytic error bounds.

## Coverage

| Source | Lean implementation |
| --- | --- |
| Exact degree-12 cofactor and its value at 1/2 | Reuses the checked `PrymDoubleConicPell.Cofactor` |
| Two-factor compact nonvanishing and integer lower bound | `FactorLower`: generic scaling lemma, frozen `|P_h| >= c R²`, logarithmic version, equality with the actual homogenized frame |
| Global section proximity | `Proximity`: one compactly chosen scale, `L >= 1`, exact boundary log identity, finite comparison error; `Normalization`: normalized section value and scaling invariance |
| Transverse smoothing section | `Analytic`: section/unit identity and limit, vanishing log-length change, transport of both node remainders |
| Unsquared stable-frame Hodge norm | `Analytic`: period determinant theorem plus convergent invertible A-period change and regular reference metric |
| Standard one-node delta theorem | Explicit named field `NodeRealization.standard_delta_degeneration`, with 11/9 and -6 coefficients; not reproved |
| Local-to-global uniformity | `LocalNode` produces remainder limits; `Gluing` proves compact local boundedness and extracts global constants |
| Arithmetic lower bound | `Arithmetic.arithmetic_coercivity`; `NumberField.number_field_boundary_coercivity` consumes the existing actual all-place trait theorem |
| Correlated Noether identity | `Closure.correlated_noether_error`, retaining the genus normalization constant |
| Whole rational family bound and Prym consumers | `Arithmetic.all_rational_uniform_bound`, packaged by `Results` |
| Compact 5/13 limit | `SequenceResults` applies the same whole-family inputs using `Closure.compact_ratio_from_correlated_error` |
| Pell 43/108 limit | `SequenceResults` applies the same whole-family inputs; `Limits`: bounded H minus log denominator, existing exact boundary comparison, same correlated identity |
| Generic pencil coefficient criterion | `Closure.general_correlated_error`, `general_uniform_coefficient`, coefficient-three threshold, plus the nonpositive-coefficient case |

The optional explicit polynomial J and the displayed rational choice of c
are not needed or certified here. The proved c is an existential positive
minimum on the real unit circle. Likewise the many-factor sufficient source
for r in §9 is not a new theorem here: the generic numerical criterion takes
an independently proved lower bound. The two-factor bound supplying r=2 for
this pencil is proved in full.

## Standard realization obligations

The frozen polynomial identities and elementary integer estimate are
unconditional Lean theorems. The full arithmetic and analytic consumers
still require the source's geometric realizations:

- actual stable weighted-projective family and interpretation of the simple
  critical points as transverse nonseparating nodes;
- basepoint regularity on the surface, adjunction and relative base change;
- actual global Cartier pairs, integral frames and compatible traits;
- identification of the chosen P and A as periods of a nonvanishing stable
  Hodge frame, normalized plumbing limit, and the unsquared Hodge norm law;
- the standard delta degeneration theorem and numerical Noether convention;
- separate actual RR identities for the two Prym degree consumers.

`NodeRealization` encodes exact section/unit and metric identities and local
period/frame limits. It does not construct a geometric family from a free
positive matrix. Supplying an actual instance remains an explicit task.
Uniform boundedness is proved from these local realizations and smooth
continuity on the compact real unit-circle parameter space.

The all-place theorem retains exceptional primes, including 2, and uses the
existing number-field ramification/residue-degree normalization. There is no
bounded stable-extension-degree assumption and no replacement of D by a
conductor or radical. Primitive pairs are required by the arithmetic family
consumer; the elementary polynomial estimate does not require primitivity.

The output is not a universal genus-three BMY theorem, not an algebraic-
parameter result, not a common-cover anomaly comparison, and not a proof of
Prym kernel positivity. A clean kernel audit does not discharge the named
standard geometric and analytic hypotheses.

## References and validation

The precise local normalization follows Robin de Jong,
[Faltings delta-invariant and semistable degeneration](https://arxiv.org/abs/1511.06567),
equations (1.4), (1.6), and the continuous-remainder convention; numerical
Noether uses [On the height of Gross–Schoen cycles in genus three](https://arxiv.org/abs/1711.02990),
equation (4.3). Its fixed genus constant is retained rather than set to zero.

`KernelAudit.lean` checks every declaration, including private and generated
ones, in the twelve implementation modules against the kernel environment
and traverses their transitive axiom dependencies. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. Build and source-gate
receipts are recorded in `CHECKS.json`; earlier reports are not overwritten.
