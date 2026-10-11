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


## Reverse iteration: §8 fixed-class, bad image and global pole (2026-10-11)

Continuing on `codex/faltings-branch` without merging to main, the following
three WIP sources advance the proof from the printed terminal statements:

1. `DivisorZetaFixedClassLattice.lean` (`b9aaff0`) proves the precise
   lattice-power convergence in Faltings p.421:
   for a discrete `ℤ`-lattice `L` of real rank
   `n * [K:ℚ]`, the sum over `f ≠ 0` of
   `‖f‖ ^ (-s*r*[K:ℚ])` converges when `s > n/r`.
   The result uses `ZLattice.summable_norm_rpow`, whose **exact signature
   was checked in the repo-pinned Mathlib commit
   8f9d9cff6bd728b17a24e163c9402775d9e6a365**.
   This is not yet a proof of the comparison with the logarithmic
   Arakelov norm, the `K`-unit quotient, or the fixed-class positive pole.
2. `DivisorZetaBadImageDensity.lean` (`57e9b7d`) proves the
   **conditional Theorem 9(a) density-zero conclusion**: if the
   bad-image subseries is summable at the main-class pole, positivity
   and monotonicity give a local uniform bound, and the main positive
   pole gives ratio tending to zero. The remaining geometrical/dimensional
   obligation is to construct the locus of sections with image degree drop,
   prove it is a proper `K*`-stable algebraic subset, and apply Faltings's
   p.421 lower-dimensional subvariety counting estimate. No density-zero
   proposition was assumed.
3. `DivisorZetaGlobalPole.lean` (`014a21b`) proves the reverse
   **conditional Theorem 8 global-pole assembly**. From fixed-class
   right-hand limits, a *single* summable majorant uniform both in class
   and in `s` near the pole, and a positive residue for one class, it
   obtains a positive global residue. This uses Mathlib's exact
   `tendsto_tsum_of_dominated_convergence` theorem, verified to exist
   at the repo-pinned Mathlib commit in
   `Mathlib/Analysis/Normed/Group/Tannery.lean`.
   Positivity is deduced from summable nonnegative class residues and
   one positive class; it is not an input.

**Important uniformity firewall:** Faltings's p.422 classwise lower
bound has a positive quadratic term `-⟨E,E⟩/(2gd)`, but that inequality
alone controls the minimum height in each class, not automatically
the total section-lattice zeta mass in the class. The next honest gate
must prove a uniform (in `E`) lattice-counting/covolume bound strong
enough to dominate the entire classwise renormalized series by a
summable Gaussian. This is the exact missing hypothesis `hUniform` in
the new global-pole theorem, and must not be silently inferred merely
from negative definiteness. The still-missing finite-index choices
and quotient by `K`-units on p.421 require their own geometric check.

**Acceptance statuses:** all three new Lean sources are source-committed
but NOT yet compiler verified, kernel-audited or attached to the actual
geometric divisor types. They are outside the accepted import root.
No Github Actions workflow was triggered and no proof-completeness claim
is made. The local execution environment has no `lean` or `lake`
binary and cannot download them through DNS; keep verification blocked
rather than calling the unverified declarations proved.

**Narrow verification order** (not one huge import/build):

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaFixedClassLattice.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaBadImageDensity.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaGlobalPole.lean
```

The reverse critical path is now:
- **§8 Theorem 9(b):** actual cover divisor lifting/recovery/projection, plus
  Theorem 8 cover-series convergence and base positive pole.
- **§8 Theorem 9(a):** actual proper bad-image algebraic locus and strictly
  lower-dimensional section-subseries estimate.
- **§8 Theorem 8:** fixed-class positive pole, actual class-uniform section
  counting (the primary analytic gap), then attach the p.422 Hodge/adjunction
  Gaussian lower bound to an actual finitely generated arithmetic divisor
  class lattice. The present Tannery statement is the precise conditional
  endpoint of the final global summation.
- **Glue back toward §5/§2:** the genuine semistable surface intersection
  pairing, adjunction, degree-zero height negativity, and divisor/section
  lattice identifications. The already checked §3 Green work does not need
  to be re-created in this §8 iteration.

After these last-section gates, continue to §7 and §6 separately rather
than inventing a dependence of §8 on genus-one theta/Noether.

## Reverse §8: shape-independent packing and comparison firewall (2026-10-11)

This iteration produced three WIP Lean modules on the EXISTING branch, not on main:

- DivisorZetaCoerciveGaussian.lean (86a1be4): completes the square in the exact p.422 class-height lower bound, from independently supplied Hodge coercivity and linear intersection bounds. It derives positive quadratic suppression rather than assuming it.
- DivisorZetaDyadicPoleFactor.lean (ebc291c): proves t/(1-exp(-t)) <= 2 for 0<t<=1. This uniformly cancels the simple-pole geometric-series factor near the critical exponent.
- DivisorZetaDyadicShell.lean (8d92223): proves the finite-shell inequality using separately supplied packing-count and termwise power-weight bounds. It does NOT assume a class-uniform zeta estimate.

### Mathematical reduction: no covolume uniformity is needed for the COMPARISON lattice series

Let k=[K:Q], let n_E be the dimension of the generic-fibre section space of O(D0+E), let N=k*n_max be the maximum real section dimension in degree d, and put q(s)=s*r*k. This follows the printed p.421 squared-L2 comparison series, whose power is -s*r*k/2 on the squared norm.

**Shape-independent packing lemma.** A Euclidean lattice Lambda in dimension at most N, with shortest nonzero vector length rho>0, has rho-separated points. Packing disjoint radius-rho/2 balls in a radius-(R+rho/2) ball gives

    #(Lambda intersect B(0,R)) <= (1+2R/rho)^N.

For dyadic shell j>=0 (2^j rho <= ||x|| < 2^(j+1) rho), its cardinality is bounded by 5^N * 2^(jN). For q>N, summing the reciprocal powers gives the uniform lattice-SHAPE-free estimate

    sum_{x in Lambda, x != 0} ||x||^(-q)
       <= 5^N * rho^(-q) / (1-2^(-(q-N))).

Unlike a bound based on a chosen lattice basis, its constant depends only on N and q, not on the varying lattice's covolume or aspect ratios. This improves the older ledger's apparent demand for a separate uniform covolume comparison. The geometric packing theorem is still to be formalized, so this is presently a mathematical derivation, not a checked Lean theorem.

**First minimum from p.422.** Faltings defines lambda_E(f) as the weighted sum over archimedean places of the integral of log ||f||. Jensen (normalizing the total archimedean multiplicity to k) gives

    lambda_E(f) <= k * log ||f||_(2,average).

If the proved p.422 intersection estimate yields lambda_E(f) >= A_E = a ||E||^2 - b ||E|| - c for all nonzero integral sections f, then rho_E >= exp(A_E/k). Outside a finite set of E, A_E >= 0 and rho_E >= 1.

For s0=n_max/r, the shell exponent gap is q(s)-N=r*k*(s-s0). The elementary pole lemma, applied with t=(q(s)-N)*log 2, gives for s just above s0:

    (s-s0) * sum_{f != 0 in Lambda_E} ||f||^(-q(s))
       <= [2 * 5^N /(r*k*log 2)] * exp(-r*s0*A_E).

The right side is Gaussian in the divisor-class parameter E; negative definiteness and finite generation of the Mordell-Weil/class lattice would make it summable. Classes inside the finite exceptional ball are treated individually. This is the source-faithful route to the uniform envelope in the existing conditional Tannery endpoint.

### Crucial direction of the ORIGINAL arithmetic-divisor comparison

Jensen has the WRONG direction for the needed majorization of the source Dirichlet series:

    lambda_E(f) <= k*log ||f||_2
    implies exp(-sr*lambda_E(f)) >= ||f||_2^(-sr*k),

not <=. Therefore the packing estimate **does not yet prove** Faltings's global Theorem 8, even conditionally on the known Hodge estimate alone.

The real next geometric step is a UNIFORM reverse logarithmic-to-L2 norm comparison, after choosing one balanced representative of each K-unit orbit. A possible proof must (i) show a bounded log-integral versus local L2-norm defect for normalized holomorphic sections varying in the fixed-degree compact Picard family; (ii) use the Dirichlet-unit logarithmic lattice to balance the norms at all archimedean places, with constants independent of E; and (iii) embed the chosen representatives injectively into the original integral-section Euclidean lattices. None of (i)--(iii) is currently proved or to be treated as a black-box equality. The class-lattice packing argument can be attached only AFTER these steps.

The rank bound and explicit fixed-class series comparison require their own geometric instantiations on the regular semistable arithmetic surface. This remains a reverse conditional proof, not a completed source theorem. All new source files are committed but lack Lean compilation and kernel-axiom receipts. No workflows were run or broad imports introduced.


## 2026-10-11 iteration — source-specific GREEN-to-Epstein bridge (p.393, pp.420–421)

**Change in strategy at the exact earlier §8 bottleneck:** the earlier draft proposed compactness of a relative Picard/projective bundle to reverse Jensen. This is unnecessary if we reuse Faltings's original Green divisor metric, and it would have been dangerous to treat its missing global geometry as an automatic compactness claim.

For a nonzero holomorphic section f of a degree-d admissible Hermitian line on a complex fibre, with its zeros Q_1,...,Q_d counted with multiplicity, the original Green divisor metric should produce the almost-everywhere identity

    log ||f(P)|| = c_f + sum_(i=1)^d log G(P,Q_i).

Faltings p.393 fixes integral log G(P,Q) dμ(P) = 0, so c_f = integral log ||f(P)|| dμ(P). If log G(P,Q) <= B on the ORIGINAL compact fibre, uniformly in P and Q, then

    ||f||_L2^2 <= exp(2*c_f + 2*d*B).

This is a strict, source-derived **UPPER** comparison, not a reversal of Jensen without extra geometric input. Its pointwise finite-zero and probability-integral implications are coded in DivisorZetaGreenL2Upper.lean (commit 9401054). The genuine divisor factorization and UNIFORM two-point Green upper bound must still be constructed/attached to the ORIGINAL geometrical line metric; current ComplexFibreMultiplicativeGreen and CartierGreenWeightExistence only give a fixed-pole function/local coefficient, not this all-divisor theorem.

At infinite places v let eps_v=1 (real) or 2 (complex), k=sum eps_v=[K:Q], a_v=log ||f||_(L2,v), and c_v=integral log||f||_v dμ_v. The above estimate yields a_v<=c_v+dB for a common B depending only on the fixed complex fibres and fixed d. The actual Dirichlet unit log lattice permits a unit u with

    a_v+log|u|_v <= (sum_w eps_w*a_w)/k+R_K,

where R_K depends only on the number field. Combining both gives the correctly normalized real squared norm S(u f):

    S(u f)=sum_v eps_v exp(2(a_v+log|u|_v))
          <= k * exp(2*(lambda(f)/k+dB+R_K)),
    lambda(f)=sum_v eps_v*c_v.

DivisorZetaUnitBalancedL2.lean (commits 521f714 and f1c30a1) proves this finite weighted algebra from the two independent inputs. The previous geometric unit-balancing field is reduced in DivisorZetaDirichletUnitRadius.lean (commits 6c65cee and 4d1c876): Mathlib's **actual** NumberField.Units.unitLattice and basisUnitLattice, together with ZSpan.floor/norm_fract_le, produce a bounded log-space lattice correction and a genuine unit witness. The one omitted infinite-place coordinate and its multiplicity still require the number-field product formula. That last extension is **not** claimed proved.

The normalized right-direction per-term inequality is, for real s>=0 and r>0,

    exp(-s*r*lambda(f))
      <= exp(s*r*k*(dB+R_K)) * (S(u f)/k)^(-s*r*k/2).

This follows by monotonicity of log/exp and real powers and is coded in DivisorZetaGreenEpsteinComparison.lean (commit 83fbf18). The comparison constant depends on K, d and the fixed archimedean curves but **not** on the varying divisor class E. Thus, once actual section-orbits are injected into the integral-section lattice and the geometric factorization and weighted unit balancing are glued, the already isolated uniform packing/Gaussian class-majorant proof can provide Theorem 8's required hUniform. No extra variable Picard covolume estimate is needed.

**Status discipline:** all four modules above are UNVERIFIED Lean sources (no Lean executable, no current commit CI check or #print-axioms result). Source and namespace identities were checked against Mathlib pin 8f9d9cff6bd728b17a24e163c9402775d9e6a365; that is not Lean compilation. They are isolated and not added to RequestProject/Faltings.lean. Remaining §8 glue: (1) uniform two-point Green upper bound and actual line-factorization/normalized μ; (2) extend Mathlib logSpace unit radius to all weighted places; (3) geometric section lattice / units orbit injection and original Dirichlet series identification; (4) fixed-class meromorphic pole (not merely convergence), proper bad-image locus, and §5 Hodge form on real divisor classes.

**Focused compile order, no full project build:**
    timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaGreenL2Upper.lean
    timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaUnitBalancedL2.lean
    timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaDirichletUnitRadius.lean
    timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaGreenEpsteinComparison.lean
