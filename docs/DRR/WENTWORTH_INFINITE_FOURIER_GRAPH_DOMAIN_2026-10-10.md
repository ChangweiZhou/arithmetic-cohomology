# Wentworth §3: infinite Fourier graph domain, inverse, and unboundedness

Date: 2026-10-10.
Original base: `main@1c84b15ad6aabfdba6c8ee8194ca6511af5274e1`.
Source: Richard Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I* (2008), §3, especially p. 343 Lemma 3.3 and p. 344 Proposition 3.5.

## Actual source issue being resolved

Wentworth introduces `E_R(ε)` as an **unbounded** operator in a discussion using `L²(S¹)` both as its source and target, yet Lemma 3.3 asserts `‖E_R(ε)f‖≥‖f‖` and a uniformly bounded inverse. For a fixed inward radius \(0<\varepsilon<1\), not every arbitrary \(L²\) Fourier sequence has a harmonic continuation belonging to \(L²\) at radius \(\varepsilon\). A rigorous statement must specify the domain of the unbounded extension. Its inverse can be defined everywhere on an appropriate range without requiring the forward extension to be bounded on all of \(L²\).

In the exterior-disk **diagonal model** the positive frequencies evolve as \(\exp(n t)\), \(t=\log(1/\varepsilon)>0\), and the constant Fourier mode \(n=0\) remains fixed. The operator-theoretic claims can therefore be proved **without assuming a general compact-surface Dirichlet-to-Neumann map**. The model does not replace Wentworth's geometric construction.

## Previously accepted, reused without duplication

- `WentworthHarmonicFiniteGalerkin.lean`: actual finite hyperbolic harmonic solutions, with exterior operator allowed to mix Fourier frequencies.
- `WentworthHarmonicGalerkinInverse.lean`: checked finite Green-coercive linear inverse and energy bound.
- `WentworthGalerkinNeumann.lean` and `WentworthGalerkinTransferIdentity.lean`: checked operator-level Proposition 3.5, with noncommuting exterior P, approved in PR #17.
- `WentworthFourierTraceBound.lean`, `WentworthFourierTransferTraceBound.lean`: checked two-sided scalar \(\ell^1\) bounds.
- The accepted Faltings graph and arithmetic paper modules on the current `main` are separate and are left untouched.
- Active PRs #18/#19 address degree-one Dolbeault spectral Hodge spaces, not this Fourier graph domain.

## New proof targets

### `WentworthInfiniteFourierDomain.lean`

Define \(L^2_{\rm Fourier}=\{f:\mathbb N\to\mathbb R:\sum_n f_n^2<\infty\}\), and for \(t\ge 0\)
\[
(E_tf)_n=e^{nt}f_n,\quad
D(E_t)=\{f:\sum_n e^{2nt}f_n^2<\infty\},\quad
(B_tg)_n=e^{-nt}g_n.
\]

The Lean proof constructs the functions **on literal sequences** and the actual domain subtype, verifies both composition identities, gives a bona fide equivalence \(D(E_t)\simeq L^2_{\rm Fourier}\), shows that the inverse maps every \(\ell^2\) output to \(\ell^2\), and proves
\[
\sum_n(B_tg)_n^2\le\sum_n g_n^2.
\]
In particular, surjectivity is derived for the **diagonal graph model**, not assumed. Both maps fix the zero/constant coordinate.

This initial model uses the scalar square-summability predicate and graph-domain subtype rather than an identification with the actual analytic \(L^2(S^1)\) Fourier transform. It does not construct a bounded `ContinuousLinearMap` from that Hilbert space, and it does not construct the geometric \(E_R(\varepsilon)\).

### `WentworthInfiniteFourierDiskBridge.lean`

Take the **already constructed** finite Galerkin system and choose exterior disk \(P=\operatorname{diag}(\omega_i)\). Prove its Green positivity directly, and derive using \(\cosh x+\sinh x=e^x\)
\[
E_tf_i=e^{\omega_i t}f_i,\qquad
N_tf_i=\omega_i e^{\omega_i t}f_i,\qquad
N_tE_t^{-1}=\operatorname{diag}(\omega_i).
\]
This is a bridge to accepted finite operator definitions, not a separate artificial exponential law.

### `WentworthInfiniteFourierUnbounded.lean`

On a unit single-mode vector \(e_k\), \(\|e_k\|_{\ell^2}^2=1\), whereas \(\|E_te_k\|_{\ell^2}^2=e^{2kt}\). For **every fixed \(t>0\)** these ratios are unbounded with \(k\). Prove the formal negation of a global squared-energy bound even on the finitely supported core, notwithstanding the bounded total inverse. The zero mode remains included in the model.

### `WentworthInfiniteFourierProperDomain.lean`

Strengthen the unboundedness diagnosis to a **literal strict-domain example**.
For (t>0), choose the input (f_n=e^{-nt}). Its squared coefficients form
the convergent geometric series with ratio (e^{-2t}<1), so (finell^2).
Nevertheless, the inward continuation is (E_tfequiv 1), which is not
square-summable. The new `inward_domain_proper` theorem exhibits
[
  exists finell^2_{mathrm{Fourier}}quad f
otin D(E_t).
]
This removes the ambiguity inherent in the source's phrase “unbounded operator
(L^2	o L^2)”: our model explicitly proves that the natural domain is a
proper subset of the input coefficient space. It does **not** assert that this
specific (f) is a boundary trace of a globally smooth function on an
arbitrary compact surface.

## Verification

**Verified.** [Focused GitHub Actions run #38076101404](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38076101404) compiled **3,116 Lake jobs** with Lean 4.28.0 and the pinned Mathlib, including the infinite graph-domain, the finite Galerkin disk bridge, unboundedness, and proper-domain witness modules. Exactly **26 `#print axioms` endpoints** were reported. The union of their recursive axiom dependencies is **`propext`, `Classical.choice`, `Quot.sound`**; there is no `sorryAx` or newly assumed theorem among the audited endpoints. The final executable source checkpoint is `f85e29e9977ca5d25b127d1ed61276a050ecf142`; subsequent branch commits in this handoff are documentation-only. This is a scoped proof build and audit, not a fresh full-repository CI or a proof of the geometric Riemann-surface continuation.

## Reconciliation against updated main

Since branch creation, `main` also merged the checked Faltings general
finite graph-projection and connected-fibre radical results at
[`bde9535`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/bde95356094340ea02694cdf593e5f2510d230cd).
That merge modifies only the independent `RequestProject/Faltings/**`
sources, their workflow and handoff. No Faltings theorem is recapitulated
or copied here. This proof branch adds only four new
`RequestProject/Archimedean/WentworthInfiniteFourier*.lean` proof modules,
its dedicated audit and workflow, and this handoff. Merge atop the
updated Faltings-inclusive main; do not replace it.

## Genuine remaining obligations

These results describe a *diagonal exterior disk benchmark*, not Wentworth's general punctured compact-surface operator:

1. Construct the real exterior geometric \(P_{R(1)}\) and prove its Green pairing from the Dirichlet integral with correct boundary orientation.
2. Prove geometric conservation of the mean mode (Lemma 3.4) via the \(\log r\) Green identity.
3. Establish exact \(L^2(S^1)\leftrightarrow\ell^2(\mathbb Z)\) Fourier isometry and the correct closed graph / domain for the **frequency-mixing** continuation.
4. Obtain surjectivity and a uniformly bounded everywhere-defined inverse for the genuine geometric \(E_R(\varepsilon)\), not by importing the special disk's diagonal inverse.
5. Combine the checked scalar trace estimates with a genuine trace-ideal product, identify the full Neumann jump on its domain, then prove the zeta-determinant continuity / BFK gluing.
6. The global theta/Green bosonization geometry, Quillen metric, GAGA and full DRR remain outside this analytic branch.

**No theorem is claimed for a general surface without these geometric producers.**

## Final accepted integration

**Merged and verified** in [PR #21](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/21), squash commit [`e27dc0ef`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/e27dc0efb324e89be6301ce6421670f02251a2e1). Parent is `main@c7eef98bec19e7a9483cd75fc5988800a4ae1cbf`, preserving the intervening checked Faltings results and combined-repository verification receipts. The accepted proof-source build is [Actions #38076101404](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38076101404): 3,116 jobs, 26 recursive axiom endpoints with exactly `propext`, `Classical.choice`, `Quot.sound` in their union. The accepted source does **not** include a geometric Riemann-surface Dirichlet-to-Neumann construction or general L² Fourier isometry.
