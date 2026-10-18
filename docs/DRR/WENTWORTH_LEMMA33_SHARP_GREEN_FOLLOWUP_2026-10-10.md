# Wentworth 2008 §3 Lemma 3.3 — next formal critical-path iteration

Date: 2026-10-10. Based **on verified PR #54**, not duplicated, and
maintained on a distinct stacked branch.

## New obstruction: the coefficient Green-positive interface does not preserve constants

The geometric exterior DtN map on a connected bordered surface annihilates
constant functions and has range orthogonal to constants, by Green/Stokes.
The repository's previous `GreenPositive Q` asserts only

    ∀f ∈ Dom(N^1/2), 0 ≤ Σ_n n|f_n|² + ⟪Qf,f⟫.

But `harmonicPosition` independently freezes mode zero for every Q. Thus
the model may discard the zero-coordinate of the initial normal derivative
while leaving its coupling to nonzero modes. This is not geometrically
admissible and makes it UNSOUND to infer the **sharp norm-one** expansion
for arbitrary inputs from `GreenPositive Q` alone.

### Exact finite countermodel, verified by Lean

The positive semidefinite initial boundary form from
P(c,x)=(c+x,c+x) is (c+x)²≥0. If the coefficient model nevertheless
forces the constant mode c to stay fixed and evolves the positive
frequency with initial velocity c+x, then f=(-2,1) evolves to
(-2,e^{-t}); for t>0 the squared norm decreases from 5 to
4+e^{-2t}. This is NOT a counterexample to Wentworth's geometric
DtN, which respects constants.

`WentworthLemma33ZeroModeDiagnostic.lean` is verified in
[CI #38100947821](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38100947821),
3103 jobs, three standard-axiom receipts.

## Constructive positive route, with exact mathematical boundary

The finite flux method proves without any sign assumption on individual
truncations:

    H(t) ≥ H(0)+2t F(0), H(t)=Σu_n(t)²,
    F(t)=Σ u_n(t)u'_n(t), F'(t)=Σ(u'_n(t)²+n²u_n(t)²)≥0.

A scalar consequence for n≥1, a=f_n, b=n f_n+(Qf)_n, is

    u_n(t)² ≥ a² + 2t a b.

At n=0 this same inequality is valid exactly when f_0(Qf)_0=0.
For form-domain f, real lp² Cauchy/Young summability yields

    Σ_n n f_n²+(Qf)_n f_n = q_N(f)+⟪Qf,f⟫≥0.

Taking the sum over n and using the Green inequality gives

    Σ f_n² ≤ Σ u_n(t)².

The passage from an arbitrary graph input to the weighted form domain
at t>0 is an independent theorem, via the checked exact factorization

    A_t f = B_t g,  A_t=I+K_t Q, B_t=diag(e^{-nt}),
    f = B_t g - K_t Qf.

The two terms are form-summable because n e^{-2nt} is bounded for t>0
and K_t=S_t² with the previously verified S_t form estimate.

The intended final sharp bounds at t>0 are:

    ‖E_t⁻¹ g‖≤‖g‖   for g_0=0, all bounded Q with GreenPositive(Q).

And on all Fourier ℓ² if Q has zero output in the constant mode:

    ‖E_t⁻¹ g‖≤‖g‖   when ∀f,(Qf)_0=0.

No smallness or Fourier diagonality of Q is used. The latter geometric
compatibility **must be proved** for the actual exterior DtN and may not be
silently inferred from the weaker GreenPositive predicate.

## Bisection status

Separate small-import modules, each with an independent narrow CI:
- `WentworthLemma33EnergyTangent`: finite tangent and one-mode estimates.
- `WentworthLemma33FluxSummability`: summable Hilbert initial flux.
- `WentworthLemma33SharpFormCore`: sum tangent inequalities for
  a form-domain graph input.
- `WentworthLemma33FormDomainBridge`: prove every positive-time harmonic
  graph input has weighted form regularity.
- `WentworthLemma33SharpInverse`: assemble the sharp inverse on
  mean-zero and zero-output-Q sectors.
- `WentworthLemma33ZeroModeDiagnostic`: checked countermodel described above.

**Do not mark the sharp inverse verified until the final focused
compiler and all recursive axiom receipts pass.** Failed builds in the
first tangent/flux slices were elaboration and scoped notation issues;
the mathematical statements were not weakened. Fixes are being tested.

This route still does not create a geometric punctured-surface DtN,
actual complex ± Fourier Parseval equivalence, a Schatten-1 ideal,
BFK determinant gluing or a global Quillen/Faltings comparison.

## Additional warning: smooth L² is not the unbounded operator domain

The original p. 344 proof says that checking smooth initial boundary data
suffices. For an unbounded inward harmonic continuation, **smooth alone
does not ensure that the trace at the inward radius remains in L²**.
Already in the diagonal benchmark, smooth nonanalytic Fourier data such
as f_n=e^{-sqrt(n)} (positive n, with conjugate negative coefficients)
are rapidly decaying in every polynomial weight, but e^{nt}f_n fails
to be square summable at every t>0. The correct statement needs a
specified graph-domain core or a proof directly for graph-domain data.

Our new sharp proof intentionally follows the second route: first prove
weighted form regularity from the *actual* graph via B_t and S_t²,
then apply scalar finite-mode tangent inequalities and convergent tsums.
Neither smooth input density in the graph norm nor analytic continuation
for arbitrary smooth data is silently assumed. This observation is a
precision warning, not a demonstration that the corrected geometric
Wentworth Lemma 3.3 is false.


## Kernel-checked results of this iteration

The mathematical work was divided into independently compiled small-import
producers. Their CI receipts are reproducible and separate:

| Endpoint / file | CI run | Build jobs | Recursive axiom endpoints |
| --- | --- | ---: | ---: |
| Zero-mode positive countermodel | [38100947821](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38100947821) | 3103 | 3 |
| Arbitrary-sign finite flux tangent | [38101210138](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38101210138) | 3108 | 2 |
| Infinite lp² Green flux and pairing | [38101212633](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38101212633) | 3131 | 5 |
| Weighted form-domain regularity of maximal graph | [38101380356](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38101380356) | 3134 | 8 |
| Sharp form-domain squared-energy estimate | [38101313238](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38101313238) | 3135 | 2 |
| Full sharp inverse on mean-zero / zero-output-Q sectors | [38101860766](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38101860766) | 3138 | 6 |

Each listed focused build passed. The union of recursively reported axioms
in every respective audit was only `propext`, `Classical.choice`,
`Quot.sound`; no `sorryAx` or new custom axiom occurred.
The complete inverse audit passed at source checkpoint
[`f82fa93ff47ce8d06079d637ab8d5797eb81eccd`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/f82fa93ff47ce8d06079d637ab8d5797eb81eccd).

The exact final theorem is

    ‖greenHarmonicInverse(t,Q,g)‖ ≤ ‖g‖

for all t>0 when g_0=0, with arbitrary bounded Q satisfying the original
weighted Green form positivity. For general g the same theorem holds if
`∀f,(Q f)_0=0`. No norm-Q smallness and no Fourier diagonality.
These are proofs about the literal mixed-mode Fourier harmonic ODE
graph, NOT about a constructed punctured-surface DtN map.

The additional `WentworthLemma33SharpGraph.lean` module states the source's
forward inequality directly on the maximal domain:
`‖f‖ ≤ ‖harmonicTraceHilbert t Q f hf‖`.
Its independent focused build [38102098173](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38102098173)
**PASSED 3,139 jobs**, with all three recursive `#print axioms` endpoints
depending only on `propext`, `Classical.choice`, and `Quot.sound`.
The exact checked executable source is
[`4db51bffeb896c9129c64f991a14497d1b73c4cd`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/4db51bffeb896c9129c64f991a14497d1b73c4cd).
Thus the forward graph estimate is also **KERNEL VERIFIED**.
These focused builds do not assert the original geometric DtN lemma.
