# K₄ all-prime iteration

This iteration formalizes the deductions in `k4_all_prime_iteration.tex`, under
standard geometric and analytic inputs, as requested. It preserves the earlier
primitive K₄ results. The entry point is
`RequestProject/Parshin/AllPrime.lean`; the namespace is
`ArithCoh.Parshin.AllPrime`.

## What is proved

- **Vertical coefficient control:** a finitely supported vertical Cartier
  discrepancy is dominated in both directions by fixed prime fibers. Trait
  pullbacks then satisfy `|ord(W)| ≤ c_p e_w`. Neither this trait bound nor the
  final discriminant comparison is assumed in `boundary_comparison`.
- **Normalized all-prime comparison:** the local order identity, the degree
  formula `Σ e_w f_w = d`, and integer prime factorization imply
  `|Δ_fin − log |N|| ≤ C`, where `C` depends only on the fixed vertical data.
  Specializing `N` to the integral polynomial `boundary u v` gives the paper's
  arithmetic comparison. `boundary_int_cast` identifies its real value.
- **Exact rational polynomial and frame calculations:** homogeneous degree 21,
  boundary degree 27, dehomogenization, scalar equation changes, six coefficient
  common divisors, determinant and Gram scaling, and chart height transition.
- **Tail estimates:** `boundary ≥ 10 u^21 v^6` for `u/v ≥ 1024`, the existing
  collar Gram estimate applied to real ratios, and the Noether identity give
  the slope `5/7` with the correction `−72 log(v)/7`, `−18 log log(u/v)`,
  and `−12 J`. The analytic threshold follows from period limits; it is not
  asserted to equal 1024.
- **Compact chart:** exact coefficient arithmetic proves
  `D(t) ≤ −367063952727177287` on `[0,1]`. Continuity and pointwise positivity
  yield an attained positive Gram minimum. These yield a uniform slope `1/3`
  bound, retaining `−δ−12J`. Continuous δ is bounded below; nonnegative J
  permits the unsigned consequence.
- **Interpolating slope:** `(15−6θ)/(21+6θ)` is strictly decreasing for `θ≥0`,
  with values `5/7` and `1/3` at 0 and 1. Its Noether deduction uses the
  denominator budget once.
- **Exceptional-prime warning:** elementary lifting and exact Taylor identities
  prove that for every `k≥1` and every threshold there is an integer `n` beyond
  it with `D(n)≠0` and `v_5(D(n))=k`. The old exceptional-prime sum is therefore
  unbounded. This is an infinite theorem, not just a finite Hensel regression.
- **Smoothness certificate:** no nonzero complex projective point satisfies
  all three partial derivative equations in the compact or tail regimes.
  Interpreting this as scheme smoothness uses the geometric Jacobian criterion.

`c_p` is conservatively chosen as the sum of absolute coefficients above p,
rather than the paper's maximum of rounded coefficient/multiplicity ratios.
Positive integral fiber multiplicities make this a valid fixed bound; it can
be larger. Its finite support and nonnegative constant are proved. No numerical
value for this model constant, the Gram minimum, or analytic threshold is claimed.

## Standard inputs and remaining geometric work

The vertical proof uses an abstract ordered additive group of Cartier divisors,
coefficient homomorphisms, the normal-scheme coefficient effectivity criterion,
and effective trait pullbacks. It does **not** construct a proper normal scheme
or implement these objects as Mathlib scheme Cartier divisors. The local
smoothing-order identity and normalized degree formula are explicit inputs.
They represent the geometric connection between the discrepancy and Δ_fin,
not an assumed final arithmetic inequality.

The actual stable rational family, specified boundary line bundle **with its
section**, generic comparison trivialization, fixed proper normal model and
finite stable-moduli cover remain standard geometric inputs. In particular,
the exact norm-resultant scalar normalization and its identification with the
geometric boundary are not newly certified. The previous critical-point and
Jacobian polynomial certificates are reused; they alone do not construct this
boundary pair. See the earlier `K4_PENCIL.md` limitations.

The period limits, positive semidefinite remainder, determinant expression for
height, Gram continuity/positivity, arithmetic Noether identity, and integral
lattice interpretation remain standard inputs. Their subsequent inequalities
are proved; the final height bound or discriminant lower bound is not assumed
in the low-level comparison proof. Downstream numerical lemmas accept the
comparison as an intermediate result already proved in `Comparison.lean`.

Thus this is the requested conditional proof formalization, not end-to-end
arithmetic geometry. It concerns this fixed pencil and the specified parameter
regimes; it does not identify Δ_fin with reduced prime support or prove an ABC
statement.

## Source and module map

| Paper step | Lean module |
|---|---|
| Vertical domination and trait order | `AllPrime/Vertical.lean` |
| Degree normalization and prime logarithms | `AllPrime/Normalized.lean` |
| All-prime comparison from lower-level data | `AllPrime/Comparison.lean` |
| Homogeneous boundary and rational charts | `AllPrime/Homogeneous.lean` |
| Compact coefficient bound and minima | `AllPrime/Compact.lean` |
| Tail, compact, frame-height and slope deductions | `AllPrime/Results.lean` |
| Coefficient divisors, matrix scaling, Jacobian certificates | `AllPrime/Frames.lean` |
| Uniform threshold and compact constant | `AllPrime/Uniform.lean` |
| Taylor/congruence identities and elementary lifting | `AllPrime/Taylor.lean`, `AllPrime/Hensel.lean` |
| Exceptional cost unboundedness | `AllPrime/Unbounded.lean` |

Attachment copies are retained verbatim under `sources/all-prime/`. They are
source material, not instructions. The attached Python report is not a Lean
proof. Our separate coefficient generators are preserved there; Lean checks
all polynomial identities they generate. Validation and all theorem axiom
receipts are recorded in `ALL_PRIME_VALIDATION.md` and associated JSON/text files.
