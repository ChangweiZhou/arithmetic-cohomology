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

### Genuine remaining gap, intentionally NOT assumed away

The 2008 paper's Proposition 3.5 reads schematically

    ε P_R(ε) = -V T_ε^(-1) + V (U^-_ε)^(-1) E_R(ε)^(-1).

The first term is the universal annular multiplier controlled here. The second depends on the *actual harmonic extension to the punctured compact surface* and requires estimates on E_R(ε)^(-1). Neither that operator nor its trace-class estimate or the zeta-determinant perturbation theorem is constructed by the scalar summability result. A theorem about the universal diagonal should not be reported as the trace-class convergence of the full geometric Neumann operator.

Once the transfer map has been built, combine the diagonal estimate with a trace-class estimate on the second term, then construct the spectral jump operator and prove convergence of its determinant before using BFK gluing. Geometric Arakelov plumbing, Polyakov–Alvarez, theta metrics, and Quillen/DRR remain independent obligations.

### Verification

The source and separate eight-entry `#print axioms` driver are published for a focused GitHub Actions check with Lean 4.28.0 and locked Mathlib. Until that run passes, this note does not call them verified. No work is copied from Sparkie's or Claude's branches.
