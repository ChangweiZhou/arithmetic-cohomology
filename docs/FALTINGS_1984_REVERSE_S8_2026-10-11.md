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


## 2026-10-11 reverse iteration: actual progress at §8 / §5 boundary

Three new WIP modules have been added **on the same working branch**, without importing into the Faltings root or merging to main:

1. `DivisorZetaMonotonic.lean` at `4cbe77f`. With a nonnegative actual divisor height `w(D)`, the exponential weights satisfy
   `exp(-t w(D)) <= exp(-t0 w(D))` for `t >= t0`. The proof builds the Summable comparison and real-axis antitonicity of the infinite series. Consequently, the Theorem 9(b) cover-bound input `C` is **derived from one Theorem 8 convergence input** at the point `sigma_base / mu`.
2. `DivisorZetaCoverPushforward.lean` at `c1c53f8`. For every exceptional irreducible base divisor, choose one effective cover divisor `E'` above it. The source projection identity `height_cover(E') = mu * height_base(E)` is the *explicit remaining geometric hypothesis*. Injectivity of the chosen lift is **derived** from a recovery map recording its irreducible base image, with `Option` used for reducible cover divisors. Mathlib's injective infinite-sum comparison then proves the full exceptional-series inequality, not an assumed `hMajorize`. The resulting conditional Theorem 9(b) now needs: actual lift/recovery/projection, Theorem 8 convergence at the separated point, and the positive base pole.
3. `EffectiveDivisorQuadraticBound.lean` at `1044bf3`. This moves backwards to Faltings p.422: if `D = sum_i S_i` consists of `d` sections and the original intersection pairing satisfies **section adjunction** `(S_i,S_i)=-(S_i,omega)` and **Hodge negativity** `(S_i-S_j)^2<=0`, then `(D,D)+d(D,omega)>=0` is DERIVED from the finite double-sum matrix inequality. The geometric passage from an arbitrary effective divisor to such a section sum after number-field extension remains open.

These three files are **NOT COMPILER-VERIFIED**: no Lean 4.28.0 executable or compiled project cache is available in the current tool runtime; Github Actions did not run (`[skip ci]`). Before using these declarations downstream, run exact-file `lake env lean` and `#print axioms` under the pinned toolchain. Do not count them as proved Lean theorems merely because they are committed. No full 8,000-module build should be used for that check.

The §8 mathematical remaining critical path, in dependency order from last assertions backward, is:
- Theorem 9(b): instantiate **actual geometric** lift/recovery/projection and finite-union over all integer `1<=mu<sqrt(m)`; use Theorem 8 convergence plus the irreducible-series positive pole.
- Theorem 9(a): produce the proper algebraic bad-image locus in each original high-degree linear system and its **strictly lower-dimensional fixed-class** Dirichlet estimate.
- Theorem 8: construct the real effective-divisor series modulo -2 components; prove its fixed-class lattice pole, positive residue and *uniform Gaussian suppression* over divisor classes. The finite-section quadratic input now has a targeted proof source but is not yet attached to real surface geometry.
- §5/§2 glue: realize vertical Hodge and arithmetic intersection/adjunction on the original regular semistable surface. This is the first unavoidable interface with the earlier forward project. §6 and §7 remain separate earlier sections in the reverse full-paper sweep, not invented prerequisites for §8.


## Additional p.421–422 class Gaussian step and source-sign audit

The primary-source **page images** were rechecked to distinguish the signs:
- p.421 defines `lambda = sum_{v|infinity} epsilon_v integral log ||f||_v dmu_v` (no leading minus), and the fixed-class Dirichlet summand is `exp(-sr lambda)`.
- p.422 obtains `(D0+E)^2 + 2gd lambda + d(omega,D0+E) >= 0`.

`DivisorZetaClassGaussianLower.lean` (commit `0d43f3e`, unverified Lean draft) now derives by actual symmetric-bilinear expansion:
```
lambda >= (-(E,E) - 2(D0,E) - d(omega,E)
           - (D0,D0) - d(omega,D0)) / (2*g*d).
```
This is the desired positive quadratic suppression term `-(E,E)/(2gd)` plus terms affine in E. Its sign was independently checked against the original page image. The still-unproved geometric step is the exact identity obtained from the divisor decomposition and finite/infinite intersection product, followed by the actual negative-definite Mordell–Weil class lattice needed for Gaussian summability.

Static source audit on the six current reverse-module drafts confirms the intended named declarations exist and reveals no standalone `sorry`/`admit` or user-defined `axiom` declarations in proof bodies. It is **not** a substitute for typechecking: no Lean compiler run, no source-closure kernel audit and no CI success on these new modules. They remain outside the accepted import root.
