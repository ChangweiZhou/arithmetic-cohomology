# Wentworth §3 — rank-one Fourier operator series

Date: 2026-10-10. Isolated successor to PR #41, created from the
already integrated and compiler-checked coefficient transfer operator
on `main`. No changes to the accepted transfer, GAGA, Mumford,
spectral-zeta, or Faltings modules.

## Existing accepted prerequisite

The combined integration commit
[`e8c6db2`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/e8c6db2846ba7b38eab1513e9e3df472b1d33729)
records a focused 9,154-job build and 40 standard-only axiom endpoints
covering the original Wentworth `transferCLM` and the bounded
harmonic remainder (plus separate DRR work). Its verification record
is `docs/Integration/DRR_ZETA_WENTWORTH_GAGA_MERGE_2026-10-10.verification.json`.
This branch does NOT re-prove or replace that work.

The accepted one-sector real Fourier space is
`H=lp (fun n:ℕ => ℝ) 2`, with coefficient 0 reserved for the
constant harmonic mode. The actual diagonal is

    D_ε f(0) = 0,
    D_ε f(n) = [2 n ε^n/(1-ε^(2n))] f(n)   (n≥1).

For 0≤ε<1 the positive diagonal weights `w_ε(n)` satisfy
`Σ_n w_ε(n)≤2ε/(1-ε)^3`.

## New exact kernel acceptance target

Define the *actual continuous linear* one-coordinate projectors

    P_n f := lp.single 2 n (f n),

using Mathlib's existing `lp.single`,
`lp.norm_single`, and `lp.norm_apply_le_norm`, and prove

    ‖P_n‖ ≤ 1,
    R_n := w_ε(n) P_n,
    ‖R_n‖ ≤ w_ε(n),
    Σ_n ‖R_n‖ ≤ 2ε/(1-ε)^3.

The source also proves `Summable (fun n => R_n)` in
the complete Banach space `H→L[ℝ]H` by Mathlib's
`Summable.of_norm_bounded`. Unlike a finite-only Galerkin approximation,
the sum is over **all** physical Fourier coefficients.

Next construct continuous linear *evaluation maps* on operators
and on lp² coordinates. By Mathlib's
`ContinuousLinearMap.map_tsum`, these evaluations commute with
the genuine operator-valued infinite sum. For every input `f`
and every Fourier coefficient `m` only the m-th rank-one term
contributes. This establishes the intended operator identity

    (∑' n, R_n) = transferCLM ε.

The identity is an actual bounded-operator equation, not a scalar
coefficient analogy.

New proof source:
- `RequestProject/Archimedean/WentworthFourierTransferNuclearCore.lean`
- `RequestProject/Archimedean/WentworthFourierTransferNuclearIdentity.lean`
- `RequestProject/Archimedean/WentworthFourierNuclearAudit.lean`
- `.github/workflows/wentworth-nuclear-rankone.yml`

## Remainder and proof boundaries

The already accepted harmonic inverse is a continuous linear
operator `I_{t,Q}` with bound `‖I_{t,Q}‖≤1+2‖Q‖`,
provided the **independently specified** exterior Green-positive
quadratic form holds on the weighted Fourier form domain.
Once this branch is kernel-checked, the next target is a rank-one
series for `R_n ∘ I_{t,Q}` with

    Σ_n ‖R_n ∘ I_{t,Q}‖
      ≤ (1+2‖Q‖) * 2ε/(1-ε)^3.

This yields a literal nuclear-series certificate of the
one-sector remainder, but it is NOT YET a Lean theorem.

**The distinction is essential:** the source has not defined a
Schatten-1/trace-norm operator ideal. A norm-absolutely-summable
rank-one series is the constructive ingredient for such an
interface, but a separate checked connection to the Schatten norm
and determinant-continuity theorem is needed.

Also still unproved: geometric exterior Dirichlet-to-Neumann map
for an arbitrary punctured Riemann surface; its correctly oriented
Green identity; Sobolev trace and boundedness of
`Q=P_{R(1)}-|D|`; the real/complex two-sign Fourier isometry;
Neumann jump operator on the actual boundary; BFK determinant gluing;
and subsequent Quillen/DRR metric comparison.

## Verification

**Verified first complete build.** [GitHub Actions run #38097114984](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38097114984), executable source commit
[`53878c34bd6664185a7cb4f1dc86e3513c46f9fe`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/53878c34bd6664185a7cb4f1dc86e3513c46f9fe),
compiled **3,122 Lake jobs**, including both mathematical producers and
the recursive-axiom audit. Exactly **19 declarations** were printed.
The complete union of axioms is `propext`, `Classical.choice`,
`Quot.sound`, with **no `sorryAx` or custom axioms**.

A subsequent source-only change simplifies the proof of the
one-mode CLM operator norm without changing the statement.
That subsequent commit is not part of the above receipt and requires
its own successful focused CI before final acceptance.

The check proves the *rank-one norm-summable presentation and
operator identity*, not an implemented Schatten ideal, operator trace,
Fredholm determinant or geometric Neumann jump theorem.
