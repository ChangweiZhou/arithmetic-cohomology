# Wentworth 2008 + Addendum: finite-mode and insertion proof producers

Date 2026-10-10. Branch: codex/wentworth-fourier-insertion-20261010.
Base: main 3bb71859cf82a801c7d6595b9e25213f6393621e.

## Primary source, precisely scoped

- Richard A. Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, CMP 282 (2008), §3 pp. 343–345: U⁺, U⁻, T, V Fourier multipliers; Proposition 3.5's two boundary equalities and the resulting elimination; Corollary 3.6's universal operator 2|V| and 1/2 determinant/length constant.
- Wentworth, *Addendum to Gluing Formulas for Determinants of Dolbeault Laplacians on Riemann Surfaces*, §3 pp. 4–5: g successive determinant insertions from K(q) to K(q−∑pᵢ), with one factor 2π per step.

## Reused work on main (not recreated)

- Archimedean/ZetaScalingLaw.lean and HeatConstructedZetaScaling.lean: positive Dirichlet-spectrum scaling.
- Archimedean/HeatConstructedZetaDeterminantScaling.lean, ComplexFibreIntegratedZetaDeterminant.lean: constructed degree-zero spectral determinant.
- Archimedean/WentworthConstants_*.lean and WentworthReconciliation_*.lean: c_g, ε_{g,d}, Deligne/Jorgenson/BGS constants, corrected Addendum Proposition 3.3.
- docs/DRR/CONSTANT_LEDGER_PRIMARY_SOURCES_2026-10-10.md: actual printed discrepancies, Addendum (9) exponent and Proposition 3.3 extra π; source verification and the unsettled 2008/Addendum a(0) offset.

## Newly formalized statements

File RequestProject/Archimedean/WentworthFourierJump.lean:

- uPlus_sq_sub_uMinus_sq: exact radial multiplier relation.
- transfer_elimination and fourier_transfer_elimination: scalar Fourier boundary-equation elimination underlying Proposition 3.5, with every nonzero denominator exposed.
- annulusUniversalMultiplier_error, _ge, _error_le: exact finite-radius correction 2 n q/(1−q) and a one-mode small-q bound, not an infinite trace-norm assertion.
- universalCircleZeta_tsum: spectrum 2(n+1) with multiplicity two; explicitly imports and uses the existing ZetaScaling.scaled_tsum.
- universalCircleDeterminant_ratio_half: exact 1/2 normalization conditional on classical ζ_R(0) and ζ_R′(0) values. Does not identify the actual jump operator.

File RequestProject/Archimedean/WentworthInsertionTelescope.lean:

- insertion_telescope: **F_g = c^g (∏_{k<g} sample_k) F₀**, following the source's forward recurrence F_(k+1) = c·sample_k·F_k (Addendum pp. 4–5).
- twoPi_insertion_telescope and twoPi_insertion_pos: 2π normalization and positivity of the **final** determinant/Gram ratio from positive initial data.
- Source audit correction: the previous reverse-oriented telescope was algebraically valid but incorrectly described the paper's recurrence. The forward replacement was checked against the rendered original p. 4 and p. 5. Do not silently reuse the reversed orientation.

File RequestProject/Archimedean/WentworthFocusedAudit.lean:
- eleven explicit Lean #print axioms endpoints. The GitHub workflow .github/workflows/wentworth-focused.yml is meant to compile and audit this closure using the repository's Lean 4.28.0/Mathlib lockfile. **Verification complete:** GitHub Actions run [38067417332](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38067417332) passed on head `d7b83daf46fd90501466156b288cee86301a7915`, building all three new Lean modules (3,105 total jobs). All eleven `#print axioms` endpoints report only `propext`, `Classical.choice`, and `Quot.sound`; no new custom axiom or `sorryAx` appears in their audited closures. The corrected forward insertion identity and Fourier elimination are kernel-checked. This **does not** establish the continuum operator, gluing, geometric bosonization, Quillen/DRR, or external comparator.

## Actual missing geometric and analytic producers

1. Construct exterior Dirichlet-to-Neumann maps and harmonic extension on the cut Riemann surfaces, with zero-mean preservation, invertibility, and Fourier boundary identification. The individual scalar mode theorem is insufficient.
2. Prove the trace-class remainder, its trace-norm convergence, determinant continuity, and the BFK factorization. A single-frequency estimate does not prove a global operator norm bound.
3. Establish Wentworth's Arakelov plumbing estimates, uniformly controlled prime-form and Green-function asymptotics (Lemmas 4.9, 4.18 and Proposition 4.6), and Polyakov-Alvarez anomaly; then derive the genus recurrence without assuming it.
4. Construct genuine admissible bundle metrics, theta norms and the insertion map on K(q−∑pᵢ). Only then instantiate the finite telescope for the *actual* spectral determinants and Gram ratios.
5. Separately complete the geometric Quillen line: degree-one spectrum and harmonic determinant, GAGA to algebraic H⁰/H¹, integral lattice comparison, Bott–Chern, and normalized Mumford/Deligne metric. It is unsound to identify the existing modeled ℂ-norm with the geometric Quillen norm by definition.

## Concurrent branches checked

- codex/drr-spectral-determinant-line-bridge-20261010 adds a degree-one span draft and a *modeled ℂ* spectral metric candidate. Its handoff explicitly says UNCOMPILED; do not merge or label as completed until separately verified.
- codex/faltings-two-papers-20261010 adds separate finite graph Faltings degeneration lemmas, not duplicate Fourier-mode analysis.
- claude/drr-gap-attack-20261010 is already an ancestor of main, so its integrated proofs need no repeated merge.
- iteration-11-sparkie-internal-dolbeault-determinant is already an ancestor of main.

No unrelated branches or uncompiled analytic candidates are silently merged. Integration should follow a successful focused build and a fresh diff against main.
