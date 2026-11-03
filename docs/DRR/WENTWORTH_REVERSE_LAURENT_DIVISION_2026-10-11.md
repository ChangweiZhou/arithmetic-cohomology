# Wentworth reverse sweep — Laurent analytic divisibility (W08 Lemma 4.9)

**Date:** 2026-10-11. **Branch:** `codex/wentworth-reverse-sweep`.  
**Original source:** Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, pp. 347–348 (PDF pages 9–10): https://math.umd.edu/~raw/papers/bose.pdf.  
**Mathlib pinned by the repo:** Lean 4.28.0, Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

## Actual mathematical result of this iteration

Wentworth's equation (4.15) uses a holomorphic Fay node-smoothing family:

```
omega_t = SUM_(m>=0) a_m(t) X^m dX
        + SUM_(n>=0) b_n(t) X^n dX/Y
X = (z_plus+z_minus)/2, Y=(z_plus-z_minus)/2,
z_plus*z_minus=t.
```

The (a_m,b_n) are analytic in the plumbing parameter. The minus-component zero limit implies `b_0(0)=0` and `a_n(0)=b_(n+1)(0)`. The source then states, **without further construction**, that `b_0(t)/t` and `(a_n(t)-b_(n+1)(t))/t` are regular at zero and defines analytic `h,f,g`.

We located and used a genuine Mathlib analytic Taylor theorem in **`Mathlib/Analysis/Analytic/Order.lean`** at the repository's exact pinned Mathlib revision:

`AnalyticAt.exists_eq_sum_add_pow_mul`.

At `n=1` it constructs an analytic remainder `G` for *any* analytic `F : C -> C` at 0. If `F(0)=0`, the Taylor constant term vanishes, giving the globally valid identity `F(t)=t G(t)`. For `t!=0`, `G(t)=F(t)/t`. This is **not** a custom axiom or a hypothesis that the quotient is analytic.

The new producer applies that theorem simultaneously to `b_0` and each analytic function `a_n-b_(n+1)`, yielding h and a sequence of analytic q_n, with exact identities:

`b_0(t)=t h(t)`, `a_n(t)-b_(n+1)(t)=t q_n(t)`.

The coefficients from Wentworth p. 348 are then

`f_n(t)=(a_n(t)+b_(n+1)(t))/2^(n+1)`,
`g_n(t)=-q_n(t)/2^(n+1)`.

The second new producer proves the **literal equality of finite truncations** of the original Fay coefficient expansion and Wentworth's (4.10) after substituting `X=(z+t/z)/2` and `dX/dz=(1-t/z^2)/2`. Its finite regrouping preserves precisely `2^(n+1)`, the `t/z` zero mode, and the `t^2/z^2` negative q term. No interchange of infinite series, or inferred analyticity of their sums, is asserted.

The third new producer encodes the unique Laurent specialization of the **opposite** component at t=0 as an ordinary `PowerSeries C` after multiplication by z. Its constant coefficient is `-b_0(0)`, while its coefficient of degree n+1 is `(a_n(0)-b_(n+1)(0))/2^(n+1)`. Formal vanishing of that one specific series is proven equivalent to the entire family of zero-order relations. The thin assembly then derives analytic quotient witnesses and all finite (4.10) identities from that single specialized series' vanishing plus analytic Fay coefficients.

## Files added

- `RequestProject/Archimedean/WentworthReverseLaurentDivision49.lean` — analytic division using Mathlib's Taylor theorem and all individual coefficients.
- `RequestProject/Archimedean/WentworthReverseLaurentRegroup49.lean` — exact finite-mode regrouping and normalized finite W08 (4.10) formula.
- `RequestProject/Archimedean/WentworthReverseOppositeSpecialization49.lean` — opposite-component formal Laurent specialization and extraction of the vanishing coefficients.
- `RequestProject/Archimedean/WentworthReverseFay49.lean` — composition of the specialization and analytic-division lemmas into the finite W08 (4.10) normal form.

No edits to the live forward Wentworth branch.

## What this actually removes from the critical path

**Closed at source level:** the previous **analytically unjustified quotients** `b_0/t`, `(a_n-b_(n+1))/t` are now analytic by a concrete upstream Mathlib theorem. The finite normal-form coefficients are obtained by exact algebra.

**Still open:**

1. **Geometric Fay producer**: construct a family of genuine A-period-normalized abelian differentials on a separating plumbing family, prove its local convergent (4.15) and identify the corresponding `a_n(t), b_n(t)`. This is NOT supplied by a formal power series constructor.
2. **Vanishing on the minus branch -> formal specialization zero**: identify `fayOppositeSpecialization` with `z_- W^-_0` as a normally convergent Laurent/Taylor germ; then use analytic uniqueness. The new source does not assume the coefficient equalities directly in its assembled theorem, but assumes precisely this one geometric formal-series vanishing statement.
3. **Normal convergence of f and g after analytic division**: coefficientwise analyticity is not enough to justify the infinite sums without a common radius and uniform summability. One route is to realize the Fay expansion as a jointly analytic function with values in a Banach space of holomorphic power series on a smaller disk, then apply the SAME Mathlib analytic-factor theorem at Banach-space level.
4. Continue stitching the genuine f,g,h family into the previous `WentworthReverseAnalyticFamily49`, `WentworthReverseCollarPatch53`, and `WentworthReverseActualPeriodMass53` producers, with explicit holomorphic and geometric identifications.

## Honest verification status

Source definitions were inspected in Wentworth's original PDF and in the **pinned** Mathlib `Analysis/Analytic/Order.lean` and `RingTheory/PowerSeries/Basic.lean`. The new Lean sources contain no custom `axiom` and no `sorry` proof placeholders. **No Lean compiler or cached Mathlib is available in the current container** (and GitHub Actions budget is already exhausted); no focused Lean elaboration or recursive axiom certificate is claimed. Exact source APIs existing upstream does not mean our modules have compiled.

The next reverse sweep should focus on the analyticity/normal-convergence theorem for the entire Fay two-variable expansion and the geometric opposite-branch zero specialization, not another redefinition of a final bosonization coefficient.
