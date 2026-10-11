# Faltings 1984 — reverse formalization, §8 first (2026-10-11)

Branch: `codex/faltings-branch` (no new branch, no merge). Source: Faltings, *Calculus on arithmetic surfaces* (Ann. Math. 119 (1984)), printed pp. 419–424. This is the **effective arithmetic-divisor Dirichlet series**, not the analytic heat/spectral zeta. Work backwards from the last assertions; earlier inputs may remain **explicit hypotheses**, not hidden fields or claimed proofs.

## §8 exact reverse dependency, right to left

1. **Theorem 9(b), pp. 423–424 (current conditional endpoint)**. For a degree-m cover φ:X'→X, Faltings assumes `g'−1 ≥ m(g−1)` (weak inequality), `d ≥ 2g'` and residue extension degree integer `1 ≤ μ < √m`. The cover's `L'=φ*L` has degree mr, and for a lift E' above E, `(L',E')=μ(L,E)`. Hence exceptional base terms are bounded by cover terms at `s/μ`. The base and cover abscissas are
   `σ=(d+1−g)/r`, `σ'=(μd+1−g')/(mr)`.
   The **exact source inequality** is `μσ'<σ`, equivalent to
   `(m−μ²)d + (μ−1)(g'−1) + ((g'−1)−m(g−1)) > 0`.
   Each term is nonnegative and the first is strictly positive when d>0, μ²<m. This proves the separation even when Riemann–Hurwitz has equality (an unramified cover). Some older repository roadmaps incorrectly strengthened `≥` to `>`.
2. **Theorem 9(a), p. 423**. Must prove that sections whose irreducible image has lower degree lie in a proper algebraic subset of the original linear system; apply the fixed-class subseries bound `Re(s)>dimension/r`. Not addressed by the current numeric step.
3. **Theorem 8, pp. 419–422**. Construct the original series over effective finite Arakelov divisors of degree d modulo orthogonal (-2)-curves. Prove the classwise lattice-series pole, uniform summation using the quadratic lower bound in divisor class E, and a positive leading pole at `(1/r) sup h⁰(X_K,O(D))`. The corollary for d≥2g requires controlling the decomposable subseries by products of smaller-degree sums.
4. **Backwards gluing**. Theorem 8 needs Faltings §5 Theorem 4 (actual Hodge negativity/height and adjunction), original global §2 Arakelov intersection, finite-generation/lattice inputs and curve Riemann–Roch. These are the **blocking interfaces**, not genus-one §7 or moduli-theoretic §6. Those two sections are independent branches of the backwards sweep; formalizing them can proceed separately but cannot be falsely asserted to feed §8.

## What was added to the existing branch

`RequestProject/Faltings/Calculus/DivisorZetaCoverDensity.lean`:

- `arithmeticDivisorCoverPole_cross_strict`: the printed cross-multiplied exponent gap with weak Riemann–Hurwitz.
- `arithmeticDivisorCoverPole_separated`: normalized abscissa separation including denominator r.
- `divisorSeries_density_zero_of_pole_and_bounded`: quantitative ε-δ density-zero estimate from positive base pole and bounded exceptional contribution.
- `theorem9b_fixedResidueDegree_conditional`: combines the strict gap, a *visible* Theorem 8 base-pole lower bound, a *visible* cover-series upper bound away from its pole, and a *visible* geometric exceptional-term majorization.

The current endpoint is for **one fixed μ**. The finite union over all admissible integer μ, the actual arithmetic-divisor zeta definition, the counting majorization, cover-series convergence and Theorem 8 positive residue are outstanding. This is not yet Faltings Theorem 9(b), and definitely not Theorems 8–9 as an unconditional original-geometric result.

## Verification gate and immediate next task

No Lean compiler is installed in the available execution container and a GitHub workflow has NOT run for this change (`[skip ci]`). The source is therefore **UNVERIFIED**, not accepted into the main import root; it contains no `sorry` or custom axiom declaration. A local Lean 4.28.0/locked-Mathlib focused check must precede marking the proof verified:

```bash
lake env lean RequestProject/Faltings/Calculus/DivisorZetaCoverDensity.lean
```

After typechecking, build a **finite-μ union theorem** and then prove the actual cover-series majorization from divisor pushforward and projection formula on the source curve. Work on the same branch; do not repair irrelevant §3 heat-parametrix infrastructure just to progress §8. In parallel track §7 genus-one eta/Delta calculations as an independent earlier-section obligation. Cross-check any merge only after inspecting newer `main` sources.


## Same-branch continuation: all finite residue degrees

`RequestProject/Faltings/Calculus/DivisorZetaFiniteUnion.lean` has now also been
added at commit `b1b8d85` (still **UNVERIFIED**):

- `divisorSeries_density_zero_of_finite_majorant`: proves the finite exceptional-series sum is locally bounded and density-zero when the base has a positive simple-pole lower estimate.
- `theorem9b_finiteResidueDegrees_conditional`: derives the fixed-μ strict gap separately for every integer μ in a finite index set, proves each bound from the explicit cover hypotheses, then handles their sum. It does **not** assume zero density for any μ.

This removes the *numerical/finite-union* proof bottleneck in Theorem 9(b), subject to Lean verification. The remaining real mathematical bottlenecks are supplying the actual divisor series and the three interface estimates from original geometry. In particular, the input `hUnion` is the unproved divisor lifting/degree partition, **not** a harmless set-theoretic axiom. Do not call Theorem 9(b) proved until it is discharged.
