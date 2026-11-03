# Wentworth (2008) Lemma 3.3: operator-domain clarification

Date: 2026-10-10. Scope: *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, §3, printed pp. 343–344.

## What the original statement actually says

On p. 343, the source labels `E_R(ε)` **unbounded** but writes
`E_R(ε):L²(S¹)→L²(S¹)` and says its extension is defined for every
`f∈L²(S¹)`. Lemma 3.3 subsequently states
`‖E_R(ε)f‖≥‖f‖` for all `f∈L²(S¹)`.
The p. 344 proof explicitly treats smooth inputs first, using a
nonnegative Dirichlet energy flux. The quantifier cannot be interpreted
as an everywhere-defined Fourier-to-Fourier operator.

The appropriate closed-operator reading is

    D(E_R(ε)) := {f∈L²(S¹) : harmonic continuation at ε has L² boundary trace},
    E_R(ε):D(E_R(ε))→L²(S¹),
    ‖E_R(ε)f‖≥‖f‖ for f∈D(E_R(ε)).

An inverse that is everywhere defined and bounded on the output space
does **not** imply the forward operator is defined on all of L².

## Constructive diagonal example and explicit correction

Writing t=log(1/ε)>0 on one real Fourier sector,

    (E_t f)_n = exp(n t) f_n,   (B_t g)_n = exp(-n t)g_n.

The explicit `f_n=exp(-n t)` is in ℓ² but E_t f=1 is not.
Thus the natural domain D(E_t) is a proper subset of ℓ² for every t>0.

The already checked repository modules prove:
- `WentworthInfiniteFourierDomain`: inverse on the square-summable graph, squared-energy contraction and domain equivalence;
- `WentworthInfiniteFourierProperDomain`: strict properness of the raw-sequence domain;
- `WentworthFourierLpBridge`: identification with actual complete Mathlib lp².

The new isolated additions give:
- `WentworthLemma33DomainCore`: a subtype of actual lp² for the maximal domain, an actual bijection `CorrectDomain t ≃ H`, and sharp `‖f‖≤‖E_t f‖` on its domain;
- `WentworthLemma33Counterexample`: properness in actual lp², excluding a total Hilbert-space forward map;
- `WentworthLemma33ClosedGraph`: closedness and exact graph characterization for the diagonal case and, conditionally on the existing Green positivity input, for the genuinely frequency-mixing harmonic ODE model.
- `WentworthLemma33MixedProper`: for every bounded noncommuting Q with Green positivity, choose w_n=e^{-nt} and f=(I+K_t)^{-1}w. The genuine coefficient harmonic extension E_t f is the non-lp² constant sequence. Hence the mixed harmonic graph is a strict subset of H for any t>0 (no small-Q assumption).

For mixed Q the previous checked all-time inverse is bounded by `1+2‖Q‖`,
**not** the sharp 1 of Wentworth's geometric Lemma 3.3.
The latter still requires an actual geometric Green-energy flux theorem.

## Bisection / verification protocol

Keep each new producer separately compilable by its direct imports.
Do not import the broad `RequestProject.Archimedean` root.

1. Compile only `WentworthLemma33DomainCore` (type/domain and inverse identities).
2. Compile only `WentworthLemma33Counterexample` (properness witness).
3. Compile only `WentworthLemma33ClosedGraph` (closed graphs and geometric-model interface).
4. Compile only `WentworthLemma33MixedProper` (additional strict-domain witness for noncommuting Q).
5. Compile `WentworthLemma33Audit` and inspect every `#print axioms`.
6. Compare against moving `main`, preserving concurrent Faltings/DRR work.

A compile failure in one group must be localized there; do not replace
missing lemmas with an axiom, `sorry`, a weaker statement, or an
abstract assumption of the desired conclusion.

## Exact remaining geometric dependency

This repair is **not** a formal proof of Wentworth Lemma 3.3 for all compact
punctured Riemann surfaces. It remains to construct the actual DtN map,
outward-normal Green flux identity, Sobolev/Parseval boundary map, and
the geometric harmonic extension/restriction operator. No full BFK
trace-determinant or bosonization theorem is inferred from these models.

Source: https://www.math.umd.edu/~raw/papers/bose.pdf#page=5

## Verified initial checkpoint and current extension

The initial producer/audit checkpoint `c79d104fc633648c978b788c42854c5ff1410dff`
passed [GitHub Actions run #38099721294](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38099721294):
3,145 Lake build jobs and exactly 12 recursively printed theorem endpoints,
with only `propext`, `Classical.choice`, `Quot.sound` in the proof closures.
This initial receipt covers the first three new modules. The second
run below separately checks the later mixed-Q proper-domain extension.

## Final focused CI acceptance

The full producer and audit source at
[`454700c4549118c8e38ae580609518d448c123ab`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/454700c4549118c8e38ae580609518d448c123ab)
passed [GitHub Actions #38100148534](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38100148534):
**3,146 Lake build jobs**, all four theorem-producer imports, and **14 explicit
recursive `#print axioms` results**. The entire axiom union was
`propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or custom axioms.
No whole-repository post-merge build is asserted. Documentation-only changes
since that executable-source commit do not alter any checked Lean code.

The exact corrected statement for the current coefficient model is:
for every positive log-radius and every bounded Q satisfying the already
verified weighted Green-positive hypothesis, the harmonic continuation
is defined on a **proper**, closed-graph domain, has an everywhere-defined
bounded inverse, and its graph is exactly the model's literal harmonic
ODE trace. The sharp norm-one lower bound is verified only for the
diagonal model. A geometric punctured-surface realization remains open.
