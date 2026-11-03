# Wentworth unified dual-front iteration — 2026-10-11

Canonical branch: `codex/wentworth-branch`. The historical `codex/wentworth-reverse-sweep` alias is fast-forwarded to the same head after publication. Both histories remain preserved by merge commit `0e36a91e3fe9d0d6e2f8c866f8d4cf951b9d7b89`.

## Forward: genuine small-circle exterior Fourier correction

New producer: `RequestProject/Archimedean/WentworthForwardSmallCircleDefect.lean`.

The existing TRUE compact-surface exterior real DtN correction is the everywhere-defined real-Haar bounded operator

  B(a,b) = Λ_ext(a) - |D|,     ‖B(a,b)‖ <= 2/(b-a),

where a is the logarithm of the physical inner radius, b the fixed outer comparison radius, and a < b. The norm estimate and original geometric nature of B were established previously in `ComplexFibreGeometricExteriorDtNRealBoundedFourier.lean`.

This iteration formalizes the quantitative epsilon version:

  for each epsilon > 0 and fixed outer coordinate disk b, there exists a0
  such that every a <= a0 has a<b and its original smaller coordinate disk
  lies in the actual chart, and ‖B(a,b)‖ <= epsilon.

An explicit threshold is a0 = b - (2/epsilon + 1). No independent geometric operator bound or boundary trace-density assumption is added. This is the true small-disk limit needed before Wentworth Corollary 3.6.

**Remaining forward gap:** operator-norm convergence DOES NOT imply trace-class convergence or continuity of zeta/Fredholm determinants. The original smooth harmonic-exterior core is still known dense in real L² but NOT proved to be a graph core for the full H¹ Fourier domain. The exact forward next step is to attach the proven `WentworthForwardRealGraphCore` finite real Fourier graph modes to genuine harmonic exterior lifts/approximants with joint value and normal convergence. In parallel, establish trace-ideal control of the genuinely geometric jump remainder (not merely the diagonal annulus symbol). The previous universal `1/2` zeta normalization is only a model numerical endpoint.

## Reverse: local Fay convergence and analytic uniqueness

Three new producers:

- `WentworthReverseFayGermUniqueness.lean`: turn a genuine opposite-component analytic germ (represented by its Fay coefficients) and its local vanishing into zero formal Laurent specialization by Mathlib's pinned `HasFPowerSeriesAt.eq_zero_of_eventually`. This removes independently assumed coefficientwise vanishing.
- `WentworthReverseLaurentConvergence49.lean`: obtain the preceding analytic germ representation from the locally convergent original scalar Laurent series via `hasFPowerSeriesAt_iff`. The analytic quotient witnesses follow by the previously established Taylor theorem.
- `WentworthReverseFayNormalConvergence49.lean`: prove the Laurent series is absolutely summable on `|z|<R` from the genuine Cauchy-shaped coefficient estimate `‖c_n‖ <= M R^{-n}`. This constructs the series and its local `HasSum`, so normal summability is no longer an independent assumption.

The new reverse dependency is:

  uniform Fay/Cauchy coefficient bound + actual limiting differential germ identification
    -> local convergent Laurent series
    -> analytic germ representation
    -> vanishing of opposite normalized differential
    -> zero specialization and all coefficient relations
    -> analytic division by t
    -> finite Wentworth Lemma 4.9 normal form.

**Remaining reverse gap:** construct the actual A-period-normalized holomorphic differential family on the separating plumbing surface and establish a common coefficient estimate from its jointly holomorphic Fay expansion. Its local germ must be identified with the constructed Laurent sum, including the chosen square-root coordinates and the exact 2^{-(n+1)} normalization. Then establish normal convergence of the two-variable t,x families, attach the genuine Arakelov canonical measure and finish the other anomaly pieces (5.4), (5.6), (5.7). These are geometric facts, not consequences of summability alone.

## Contact and verification boundary

Both paths remain in the SAME repository history. The shared forward/reverse contact `WentworthForwardReverseJumpBridge` converts a future actual multiplicative jump ratio limit 1/2 to the logarithmic input needed for the conditional Proposition 5.1 theorem. BFK, the actual disk determinant, delta degeneration, and geometric metric anomaly are still not discharged.

`WentworthDualFrontFocusedAudit.lean` imports the new slices and lists recursive `#print axioms` checks for focused local certification.

**Certification:** GitHub source candidates only, no `sorry` or custom `axiom` declarations in the new producers, NO local Lean/lake with pinned Mathlib cache, NO hosted Actions run. Do not report kernel compilation or actual determinant/formula completion. The new results are precise conditional/operator-norm and analytic-comparison implications, not the full Wentworth theorem.

Primary paper: Richard A. Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces. I* (2008), Lemma 4.9, Corollary 3.6, Lemma 5.2, Proposition 5.1, Theorem 1.3. https://math.umd.edu/~raw/papers/bose.pdf
