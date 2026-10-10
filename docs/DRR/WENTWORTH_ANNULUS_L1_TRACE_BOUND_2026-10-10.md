# Wentworth Fourier annulus: new summable two-sided correction

2026-10-10. Branch: `codex/wentworth-trace-l1-20261010`.
Parent: `main@73b2095d1b74ca250097141628d65d845469ff88` (includes the checked PR #11 Fourier elimination and corrected forward insertion formulas).

## Scope and source

Wentworth (2008), *Precise Constants in Bosonization Formulas on Riemann Surfaces. I*, §3, Proposition 3.5 and Corollary 3.6.

Writing r=ε² and indexing positive modes by m=n+1, the annular transfer multiplier has the form

    |m| (1+r^m)/(1-r^m).

Its deviation from |m| is 2 m r^m/(1-r^m). The real circle carries two Fourier modes ±m. The sum of the **explicit diagonal correction's** singular-value magnitudes is therefore

    Σ_{m≥1} 4 m r^m/(1-r^m).

The new file `RequestProject/Archimedean/WentworthFourierTraceBound.lean` connects the existing exact single-mode identity in `WentworthFourierJump.lean` to a convergent two-sided ℓ¹ series. It imports and reuses Mathlib's `summable_norm_pow_mul_geometric_div_one_sub` and `tsum_coe_mul_geometric_of_norm_lt_one`; neither theorem is re-proved.

### Kernel theorem targets

For 0≤r<1:

1. positive-mode contraction: r^(n+1)≤r<1;
2. exact two-sided Fourier correction identity: E_n(r)=4(n+1)r^(n+1)/(1-r^(n+1));
3. E_n(r)≥0 and the sequence is summable;
4. pointwise majorant E_n(r)≤[4/(1-r)] (n+1)r^(n+1);
5. **quantitative summation inequality**
   
       0 ≤ Σ_{n≥0} E_n(r) ≤ 4r/(1-r)^3.

Thus the model two-sided Fourier correction is ℓ¹ and its summed magnitude is O(r) as r→0. A limit theorem is a subsequent small attachment, not a substitute for this explicit quantitative estimate.

### Separate transfer-factor symbol

`RequestProject/Archimedean/WentworthFourierTransferTraceBound.lean` handles the second summand of Proposition 3.5 *before* multiplication by the harmonic-extension inverse:

    V (U^-_eps)^(-1) E_R(eps)^(-1).

For frequency m≥1, the literal U-minus multiplier is
    U^-_eps(m) = (eps^m − eps^(−m))/2,
whose inverse is −2 eps^m/(1−eps^(2m)). The Lean declarations
`uMinus_inverse_reciprocal` and `twoSidedTransferSymbolWeight_eq_uMinus`
connect the coefficient to the already formalized U-minus algebra.
With both Fourier orientations the scalar weight is

    H_m(eps) = 4m eps^m / (1−eps^(2m)).

For 0≤eps<1, this is bounded by 4m eps^m/(1−eps^m), and hence

    0 ≤ Σ_(m≥1) H_m(eps) ≤ 4eps/(1−eps)^3.

This does not bound the full product with E_R(eps)^(-1) until the
geometric harmonic-extension map, its operator norm, and the
trace-ideal multiplication inequality have been constructed.

### Genuine remaining gap, intentionally NOT assumed away

The 2008 paper's Proposition 3.5 reads schematically

    ε P_R(ε) = -V T_ε^(-1) + V (U^-_ε)^(-1) E_R(ε)^(-1).

The first term is the universal annular multiplier controlled here. The second depends on the *actual harmonic extension to the punctured compact surface* and requires estimates on E_R(ε)^(-1). Neither that operator nor its trace-class estimate or the zeta-determinant perturbation theorem is constructed by the scalar summability result. A theorem about the universal diagonal should not be reported as the trace-class convergence of the full geometric Neumann operator.

Once the transfer map has been built, combine the diagonal estimate with a trace-class estimate on the second term, then construct the spectral jump operator and prove convergence of its determinant before using BFK gluing. Geometric Arakelov plumbing, Polyakov–Alvarez, theta metrics, and Quillen/DRR remain independent obligations.

### Verification

**Verified and merged.** Focused [GitHub Actions run 38068824924](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38068824924) completed successfully on proof-source commit `6e3be5250c05505340ac97ad227b6f799e41a099`. All 3,107 Lake jobs passed. Exactly fifteen `#print axioms` endpoints report only `propext`, `Classical.choice`, and `Quot.sound`; none depends on `sorryAx` or an additional named axiom. The accepted proof sources were merged via [PR #12](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/12) at commit `cde6de76cf0da9198491217d695ffecc4155fe79`. The earlier runs 38068439536 and 38068530353 independently validate the initial annular and transfer bounds. **No all-repository Lean build, independent external comparator, or full geometric trace-class theorem is claimed.** No work is copied from Sparkie's or Claude's branches.
