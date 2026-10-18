# Wentworth reverse sweep — actual period family / analytic collar seam (2026-10-11)

Branch: `codex/wentworth-reverse-sweep`; forward branch `codex/wentworth-branch` remains unchanged.

Primary source: Wentworth (2008), *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, pp. 347–349, equations (4.10)–(4.17), (4.24), and p. 351, equation (5.3).
https://math.umd.edu/~raw/papers/bose.pdf

## Achieved in this reverse iteration

**One-form compatibility (Lemma 4.9, exact, not asymptotic).**
The true plumbing overlap is `z_plus z_minus = t`. We derive the complex derivative `d z_plus / d z_minus = -t/z_minus^2`, prove
`W_minus(t,z) = (-t/z^2) W_plus(t,t/z)`
for the literal three-term Wentworth formulas, and verify the equality of the analytic arguments `z+t/z`. These statements are in `WentworthReversePlumbingTransition49.lean`. This checks that the plus and minus formulae are two presentations of one holomorphic differential rather than unrelated scalar models.

**Analytic f,g,h bound, not a new input constant.**
`WentworthReverseAnalyticFamily49.lean` takes an entire finite basis of coefficient germs
`f,g : C x C -> Fin n -> C`, `h : C -> Fin n -> C`
continuous on one fixed compact polydisk. By compactness, the norms of all coefficient functions, uniformly in basis index, have one common bound. The elementary collar inequalities for `|t| <= |z|^2` then give one common `U` with `|W_plus|,|W_minus| <= U` on the shrinking neck. This needs the analytic family itself but no independently stipulated H/F/G or bound U.

**Inverse-period bound from convergence (4.24).**
`WentworthReversePeriodBounds424.lean` takes the full period-matrix degeneration
`Omega_t -> diag(Omega_plus,Omega_minus)`, and positivity of the two limit imaginary period matrices. It derives a single K and an eventual bound for every entry of
`(Im Omega_t)^(-1)`.
The proof uses continuity of finite matrix inversion and the standard entrywise supremum norm; no independent bound for four matrix blocks is assumed. The lower-right inverse block has a nonzero limit and must be retained.

**Integrated canonical mass with the actual period matrix.**
`WentworthReverseActualPeriodMass53.lean` uses the true complex period matrix as a single input, derives all four inverse-period block limits and their eventual bounds, builds the DCT envelope with the existing `WentworthReverseMassFromBounds53`, and concludes convergence of the moving-component integral to `g_plus/(g_plus+g_minus)`. Unlike the earlier four-block producer, it does not separately assume four inverse-block limits or four matrix bounds.

**Patching the entire normalized differential basis.**
`WentworthReverseCollarPatch53.lean` distinguishes the two types of normalized differential on the plus component: plus-indexed differentials use W08 (4.10), minus-indexed differentials use the exchanged-component (4.11) expression. It combines the analytic collar estimates with a fixed compact core bound and eventual core/collar coverage to produce the one global eventual `U` for both coefficient vectors required by the integrated mass theorem.

## Chain now available at source level

```
true plumbing coordinate overlap z_plus*z_minus=t
  -> (4.10) and (4.11) exact one-form compatibility

holomorphic coefficient germs f,g,h continuous on compact polydisk
  -> uniform bounds for the WHOLE normalized basis on shrinking collar

compact-away core bounds + core/collar coverage
  -> a uniform bound U on R_t

complex normalized period-matrix degeneration + Riemann bilinear positivity
  -> four inverse-period limits AND one uniform K

finite Hermitian canonical density + (K,U) + measurable original
chart density + a.e. fixed-point convergence and limiting normalization
  -> dominated convergence of canonical mass (5.3)
  -> Stokes/curvature gives normal derivative term (5.8) = -1 total
  -> Lemma 5.2 / Proposition 5.1 reverse chain
```

The main remaining *geometric* dependencies are NOT solved merely by the existence of these source-level lemmas:

1. Construct the original separating plumbing family of compact Riemann surfaces, the A-cycle-normalized holomorphic differentials, and its complex period matrix; verify genuine limit (4.24) and the Riemann bilinear positivity for those objects.
2. Prove that each normalized differential has holomorphic coefficient germs f,g,h with expansions (4.10)/(4.11). The exact reverse target is W08 (4.15)–(4.18): local Laurent/coordinate expansions, fixed periods, and analytic divisibility of b_0(t) and a_n(t)-b_{n+1}(t) by t.
3. Attach coordinate differential coefficients and period pairing to the original genus-g canonical (1,1)-form, with the exact real-area Jacobian and 1/g normalization. The existing arithmetic-cohomology project contains sheafified canonical differentials and complex-fibre smooth area measures, but not yet a construction of the global normalized abelian basis with period integration and plumbing.
4. Establish uniform bounds on the compact core and the decomposition of R_t into that core and the changing collar; prove the moving-domain a.e. interior property and source canonical mass = 1 with the actual surface measure.
5. Independent branches (5.4), (5.6), (5.7), BFK gluing, Dirichlet disk determinant, jump determinant, and Faltings delta degeneration are still open in this reverse sweep.

## Verification and honesty

- Source-checked W08 pages 347–349 for the exact W_plus/W_minus expressions and the derivative change of coordinates, and page 351 for the mass statement.
- A separate symbolic algebra check gives zero for the difference `W_minus - (-t/z^2)W_plus(t/z)`.
- Upstream Mathlib APIs needed for the new source were inspected for the project's pinned 4.28.0 manifest: matrix norm entry bound, inversion continuity and determinant positivity, the compact-image continuous norm bound, and the existing dominated convergence theorem.
- **Lean/lake is not installed in this runtime.** No focused compilation, no recursive axiom audit, and no GitHub Actions verification were performed. The five Lean additions are source-level **uncompiled proof candidates** and are not yet certified theorems. There are no custom `axiom` declarations or `sorry` proof holes, but that alone is not compilation.
- No theorem defines the true `Omega_t`, canonical measure or normalized differential fields to force the target degeneration. All geometric identifications and normalization conditions remain explicit hypotheses.

Next reverse iteration should begin at the actual local Laurent splitting and holomorphic divisibility in (4.15)–(4.18), **not** invent another layer of abstract DCT or finite Fourier models. In parallel, the forward Wentworth agent can continue the geometric DtN/jump determinant chain without overlap.
