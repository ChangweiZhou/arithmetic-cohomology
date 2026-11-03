# Wentworth, unified forward/reverse iteration — signed Haar nuclear factor and Fay Weierstrass theorem

Date: 2026-10-11 (America/New_York). Canonical branch `codex/wentworth-branch`. The alias `codex/wentworth-reverse-sweep` is fast-forwarded to the same head after this iteration.

Primary source: R. A. Wentworth (2008), *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, §3 Proposition 3.5/Corollary 3.6, §4 Lemma 4.9:
https://math.umd.edu/~raw/papers/bose.pdf

The paper explicitly states in Corollary 3.6, p. 345, that
`|t|^(1/2) N_t^+ = 2|V| + (trace-class)`,
with trace norm of the remainder tending to zero. Its proof uses Proposition 3.5, the two-sided nonzero spectrum and the `ζ_{2|V|}(0)=-1` scale normalization. Consequently operator-norm convergence of the real geometric DtN correction ALONE is insufficient for the determinant limit.

## Forward: full signed complex Haar L², not a one-sided real model

**New source `WentworthForwardSignedHaarNuclear.lean`.**

The old real Fourier infrastructure proved an absolutely summable rank-one factor on only ONE positive-frequency sector of the auxiliary lp² model. The original jump operator is on the genuine complex probability-Haar circle, with two distinct signed Fourier frequencies `±m` and a one-dimensional constant mode.

We now use the existing exact `WentworthCircle.mode : Z -> H` and Mathlib's original complex `InnerProductSpace.rankOne` to construct at each `m=n+1`

```
P⁺_m = |mode_m><mode_m|,     P⁻_m = |mode_-m><mode_-m|
w_m(eps) = 2m eps^m/(1-eps^(2m))
T_(eps,n) = w_m(eps) (P⁺_m + P⁻_m).
```

Mathlib's `norm_rankOne` and genuine Fourier-basis norm one show

`‖T_(eps,n)‖ <= 2 w_m(eps) = 4 m eps^m/(1-eps^(2m)).`

This scalar RHS is literally the pre-existing `twoSidedTransferSymbolWeight`, not a new normalization. Its known summability and `4eps/(1-eps)^3` estimate imply a **norm-summable operator-valued series on the actual full two-sign complex Haar boundary space**. The same file identifies each two-mode projection with the actual Haar Fourier coefficients. This closes the old mismatch between the one-sector positive real model and the true signed complex boundary.

**New source `WentworthForwardSignedHaarComposedNuclear.lean`.**

Wentworth Proposition 3.5 requires not only `V(U^-)^-1`, but the composed correction

`V(U^-_eps)^(-1) E_R(eps)^(-1)`.

For an arbitrary bounded **complex-linear** right factor `E : H ->L[C] H`, without any commutativity or diagonal assumption, we now prove

```
∑_n ‖T_(eps,n) ∘ E‖ <= ‖E‖ * 4eps/(1-eps)^3.
```

For `0≤eps≤1/2` we additionally derive the explicit, uniform linear estimate

`∑_n ‖T_(eps,n) ∘ E‖ <= 32‖E‖eps <= 32Keps` whenever `‖E‖≤K`.

The previous Green-positive real auxiliary Fourier inverse has a uniform operator bound, but this is **not automatically the true complex two-sided geometric harmonic extension**. Remaining forward work is to identify `E_R(eps)^-1` as an operator on the exact original signed Haar space, prove its uniform bound there, and identify the corrected geometric jump operator with the composed series. That is the genuine trace-ideal input to Corollary 3.6; no determinant or Schatten-1 formalization is claimed here. A norm-summable rank-one presentation is constructive nuclear evidence but not a formal library trace-class object.

## Reverse: two-variable Fay normal convergence and holomorphic parameter derivatives

**New source `WentworthReverseFayUniformPolydisk.lean`.**

For a family of Fay coefficients `c_n(t)` satisfying a common Cauchy-shaped bound

`‖c_n(t)‖ <= M R^-n` for `|t|≤δ`,

the actual sums

`F(t,x) := ∑_n c_n(t) x^n`

are uniformly convergent on every closed `(t,x)` polydisk `|t|≤δ`, `|x|≤r<R`. The proof invokes the existing `tendstoUniformlyOn_tsum_nat` and the summable majorant `M(r/R)^n`, rather than assuming normal convergence. It also proves **joint continuity on the polydisk** from continuity of the coefficient functions, via Mathlib's `continuousOn_tsum`.

**New source `WentworthReverseFayHolomorphicParameter.lean`.**

For fixed `|x|<R`, if `t↦c_n(t)` are holomorphic on the open parameter disk, the same Weierstrass majorant proves `t↦F(t,x)` is holomorphic there (complex differentiable on the disk), by the genuine pinned Mathlib theorem `Complex.differentiableOn_tsum_of_summable_norm`. Moreover the derivative is **exactly the convergent sum of the termwise derivatives**, by `Complex.hasSum_deriv_of_summable_norm`. This is stronger than mere continuity of the Fay sum and supplies honest parameter derivative control needed for analytic quotient constructions.

**Remaining reverse work:** construct Fay's original A-normalized abelian differential plumbing family in two complex variables and deduce the common Cauchy bound from its actual holomorphic local coefficients. Only then can these analytic lemmas be applied to the real W08 `f(t,x),g(t,x)`. Joint holomorphy in `(t,x)`, the original limiting opposite-branch germ identification, and the Arakelov measure metric comparison are not yet completed.

## Current contact and certification

The existing `WentworthForwardReverseJumpBridge.lean` continues to connect forward multiplicative Corollary 3.6 to the logarithmic reverse Proposition 5.1. It remains conditional on the genuine geometric jump ratio.

Focused proof-audit consumer: `WentworthTwoFrontNuclearFayAudit.lean`.

**Source proof candidates only:** pinned Lean 4.28.0 and Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365` were checked for named theorem APIs, but local Lean/lake and the pinned Mathlib build are absent. No GitHub Actions were run, no complete compilation or recursive axiom reports exist, and no claims of completed Corollary 3.6, Proposition 5.1 or Theorem 1.3 are made. No new source file introduces `sorry` or a custom `axiom`.

Next dual-front iteration: **forward** attach the geometric `E_R(eps)^-1` to the true signed-Haar nuclear series and identify the actual jump remainder; **reverse** establish joint holomorphy and actual Cauchy bounds for the Fay plumbing differential coefficients. Both should be pursued on the same canonical branch.
