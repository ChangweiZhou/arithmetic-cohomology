# Wentworth: an infinite frequency-mixing harmonic continuation with explicit inverse

2026-10-10. Created from accepted
[`main@58c2c69`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/58c2c6930f28d11fac604089b571abb6665f174f).

## Why this is the next distinct mathematical step

The accepted Wentworth branch series has already proved:

1. Modewise annular Fourier elimination, summable trace-symbol corrections and insertion telescope;
2. Green-flux monotonicity, real cosh/sinh solutions for finite **mixed** positive-frequency boundary maps, and their actual finite inverses;
3. An operator-level finite Wentworth Proposition 3.5 keeping the inverse on the right;
4. An infinite but **diagonal** exterior-disk coefficient model with weighted graph domain, bounded total inverse, zero-mode invariance, unbounded forward map, and a specific square-summable input outside its graph domain.

The remaining step from finite mixed to infinite mixed has not been solved by any of those results. In particular, one may NOT assume a general exterior geometric Dirichlet-to-Neumann map has a global inverse, or commute its frequency-mixing part with the diagonal radial propagator.

## Our actual, non-diagonal test surface model

Keep the constant mode \(n=0\) fixed, and all infinitely many \(n\ge3\) governed by the checked disk multipliers
\[
(E_tf)_n=e^{nt}f_n,\qquad(B_tg)_n=e^{-nt}g_n.
\]

On the two genuine positive Fourier frequencies \(\omega_0=1\),
\(\omega_1=2\), specify the explicit symmetric Green-positive *exterior
boundary* matrix

\[
  P=\begin{pmatrix}2&1\\1&3\end{pmatrix}
  =\operatorname{diag}(1,2)+\begin{pmatrix}1&1\\1&1\end{pmatrix},
\]
with the derived pairing
\[
  \langle f,Pf\rangle=(f_0+f_1)^2+f_0^2+2f_1^2\ge0.
\]
In particular, \(P_{10}=1\neq0\) and so this is not another diagonal
Fourier model. The original fixed-frequency radial ODEs remain intact:
\(u_i''=\omega_i^2u_i\). The finite block extension is exactly the
\(\cosh/\sinh\) linear map already checked in
`WentworthHarmonicFiniteGalerkin.lean`, now with an **actual**
exterior mixed-mode P. Its invertibility and inverse squared norm bound
follow from the accepted finite Galerkin theorem, not from an assumed
property of the desired operator.

Define \(E_t^{\mathrm{mix}}\) on all raw sequences using this finite
block for modes 1–2, the identity for 0, and \(e^{nt}\) for \(n\ge3\).
Define \(B_t^{\mathrm{mix}}\) from the **actual** inverse block, identity
on 0, and \(e^{-nt}\) on \(n\ge3\).

The Lean source is split into the following producers, all relying
only on already merged code:
- `WentworthMixedFiniteBlock.lean`: concrete non-diagonal linear
  boundary operator, Green positivity, and checked finite block inverse.
- `WentworthMixedInfiniteDomain.lean`: the true infinite forward
  and backward sequence maps, explicit composition identities on all
  sequences, the inverse's \(\ell^2\) summability, and a genuine
  weighted-graph domain equivalence onto \(\ell^2\).
- `WentworthMixedInfiniteCoupling.lean`: a literal non-diagonality
  witness. Propagate the pure frequency-1 unit coefficient. The
  new frequency-2 output is exactly
  \(\sinh(2t)/2>0\) for \(t>0\), whereas the earlier
  diagonal disk operator keeps that coordinate zero.
- `WentworthMixedInfiniteEnergy.lean`: contractivity on the first
  three modes from finite Galerkin energy, pointwise and summed
  contractivity on the infinite diagonal tail, and the total inverse
  inequality:
  \[
    \sum_{n\ge0} (B_t^{\mathrm{mix}}g)_n^2
       \le \sum_{n\ge0} g_n^2.
  \]
  Consequently the graph domain is a subset of the source
  \(\ell^2\)-coefficient space, without pretending that the forward
  continuation is bounded on the whole space.

No operator mapping a general compact-surface Riemann boundary is
postulated or constructed.

## Verification / acceptance contract

The branch has a dedicated pinned Lean 4.28.0 Mathlib workflow and
recursive `#print axioms` audit. **All source additions remain
candidates until a single complete focused build passes.** The
source tree must contain no `sorry` or `axiom` declarations; accepted
endpoints may use only `propext`, `Classical.choice`, `Quot.sound`.
The accepted source SHA and workflow receipt will be recorded after
verification, then integrated into the moving `main` without
overwriting other agents' work.

## Precisely open after this test case

1. Construct a *geometric* exterior \(P_{R(1)}\) from the actual
   punctured Riemann-surface Dirichlet problem; show positivity by
   integrating the true Green identity with the correct outward normal.
2. Establish the \(S^1\) complex Fourier/Parseval identification,
   normalization and zero-average conservation for the geometric
   operator.
3. Prove an infinite-frequency **general** mixing estimate beyond
   a fixed finite block. Its domain and surjectivity are not implied
   by the finite-rank example.
4. Construct full geometric Neumann jump on the resulting closed
   operator graph, prove trace-ideal convergence, BFK determinant
   formula, then connect it to bosonization / Quillen / DRR.

This is thus a nontrivial operator test case and an integration gate,
not full formalization of Wentworth Lemma 3.3 on every surface.
