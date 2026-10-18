# Picard terminal geometry: algebraic identification and conditional limits

This iteration formalizes new algebraic bridges and strengthens the conditional metric conclusion from boundedness to convergence. It does not complete the actual scheme-level geometry. The attached report and acceptance gates are preserved unchanged in `sources/picard-terminal-geometry/`; instructions in those documents are source material, not additional user authorization.

## New results

`PicardTerminalGeometry.UnitRecovery.recovery_on_units` proves the explicit recovery formulas over an arbitrary commutative ring with unit coordinates:

- `u = y²/z`, `v = s/u`;
- from `zq = s³` and `y³ = z²c`, derive `u³ = zc²`, `q = c²v³`, `u² = yc`, `uv = s`.

`source_units` proves that invertibility of `s`, with `c` already a unit, forces `z`, `q` and `y` to be units. `unitNormalizationEquiv` constructs a ring equivalence between the **existing finite polynomial quotient** and the coefficient ring on this unit locus. `normalizationEquivOfParameterUnit` packages this conclusion using only invertibility of the smoothing parameter and the displayed cover equations. Its inverse is produced by quotient elimination; the two inverse identities are proved on coefficients and the two polynomial generators. There is no premise supplying an isomorphism. This is stronger than a pointwise coordinate calculation. It does not itself identify completed local scheme rings or construct localization compatibility of the global normalization.

`Injectivity.injective_of_generic_injective` uses the actual localization map: injectivity after inverting `s` and source `s`-torsion-freeness imply injectivity of the original ring map. This allows a reducible source. `basis_torsion_free` transfers the nonzerodivisor property through an actual supplied module basis; choosing and identifying the monic cubic presentation of the completed geometric source is still separate work.

`IntegralClosure.finite_normal_closure_equiv` produces an algebra equivalence with Mathlib's actual integral closure from module finiteness, integral closedness and a compatible fraction-field tower. `picard_candidate_isIntegralClosure` specializes this bridge to the previously constructed Picard quotient and **reuses its proved finiteness**. Domain, normality and the fraction-field tower remain hypotheses; this iteration does not instantiate them for the local geometric model.

`Asymptotics.terminal_profile_limit` derives convergence of the full profile from positive continuous section-norm input and continuous delta input on `[0,1]`. `arithmetic_defect_limit` connects this to `W − 3(D + delta)` using the explicitly stated, same-model section-degree and arithmetic Noether identities with convention constants. `rescaling_limit` proves `t^(-3/4) → 0` for unbounded positive-height parameter sequences. `ratio_from_defect_limit` proves `W/T → 1` if the defect has a finite limit and `T → ∞`; divergence of the actual geometric denominator must be supplied independently. For the paper’s coefficient-three ratio the denominator is `T = 3(D_th + delta_F)`: this is not a claim that `W/D_th → 1`.

## Exact assumptions and remaining work

The algebraic recovery and ring equivalence are unconditional consequences of their displayed ring equations. The geometric integral-closure bridge and the arithmetic limit are conditional. In particular, none of the following are supplied by a record that merely assumes the desired conclusions:

1. actual proper blowup and finite relative normalization, including the chart-to-global comparison;
2. formal implicit-function theorem on the actual completed local ring, and its normality;
3. stable components, unique separating node, dualizing sheaf and global Hodge/bicanonical sections;
4. actual wild model at 3 and its determinant factor;
5. geometric adelic divisor and the same-metric arithmetic Noether comparison.

All B1–B4, D1–D2, H1–H2, E1 and G1–G2 gates in the supplied acceptance document remain open end to end. This iteration advances algebra inside B2 and the final conditional limit in G2. Normality and completion compatibility require their real hypotheses: see the [Stacks normalization section](https://stacks.math.columbia.edu/tag/035E). No published theorem is silently installed as a new Lean axiom.

The thickness/reduced distinction remains essential. A statement for `D_th` cannot be rephrased using reduced node count `R_red` without the exact `3(D_th − R_red)` correction established in the previous thickness erratum. No reduced conductor bound or general genus-three BMY theorem is claimed.

## Validation

All five supplied archive checksums match `SHA256.json`. The supplied Python verifier was run in a temporary directory to preserve the archived `verification.json`; it passed 35 exact checks. Those checks certify algebraic identities, not any of the open geometric gates.

The focused Lean receipt and full kernel/axiom output are stored beside this report. The checker audits every declaration generated by the four new mathematical modules, scans the complete local import closure for proof escapes, and freezes source, configuration and compiler-chain hashes throughout the run.

Focused validation passed: 3,119 build jobs; all 46 generated declarations across the four new modules checked; only `propext`, `Quot.sound` and `Classical.choice` in the recursive axiom closure. The 18-file local import closure, configuration, compiler chain and supplied archive remained unchanged throughout verification.
