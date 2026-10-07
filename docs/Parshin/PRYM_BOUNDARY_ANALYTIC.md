# Local Prym boundary analysis proved from integrals

This iteration supplies genuine analytic proofs beneath the previous conditional one-node metric theorem. The new package is `RequestProject.Parshin.PrymBoundaryAnalytic`. It proves local integrals, convergence, normalization and local ramified-product calculations directly in Lean. Faltings, degeneration formulas from the supplied papers, general curve Riemann–Roch, and geometric Prym realization are not introduced as axioms.

The package uses kernel-checked mathlib calculus, power series, Bochner integration, dominated convergence and matrix theory. It is an analytic and algebraic foundation for a genus-three boundary theorem, **not yet a theorem about every stable curve in the compactified moduli space**.

## Actual collar integrals

Write `s = -log ρ`, `0 < ρ ≤ 1`, and use the cylinder coordinates

\[
u=e^{x+i\theta},\qquad v=e^{-s-x-i\theta},\qquad
-s\le x\le0,\quad0\le\theta\le2\pi.
\]

`PolarCoordinates` proves the coordinate derivatives and `uv=e^{-s}`. It computes the coefficient density of the usual Hodge expression `(i/2)(du/u)∧(dū/ū)` as one. This is a local coordinate calculation; the package does not construct a global manifold atlas or prove a global change-of-variables formula for a curve's metric.

The collar function is defined as an actual infinite series:

\[
\Phi=c+\sum_{n\ge0}a_nu^{n+1}
          +\sum_{n\ge0}b_nv^{n+1}.
\]

`CollarFourier`, `CollarIntegral` and `CollarLogRadius` first prove Fourier orthogonality and integrate finite Laurent sums. `InfiniteCollar` proves convergence of the functions and uses two dominated-convergence passages to identify the two actual nested integrals. The resulting Parseval identity is

\[
\int_{-s}^0\int_0^{2\pi}|\Phi|^2\,d\theta\,dx
=2\pi|c|^2(-\log\rho)
 +\pi\sum_{n\ge0}
 \frac{(|a_n|^2+|b_n|^2)(1-\rho^{2(n+1)})}{n+1}.
\]

The polarized identity is also proved. These integrals are defined before their predicted expressions are proved; no norm is assigned by definition to the right-hand side. The sufficient hypothesis is absolute summability of the coefficient norms. `AnalyticCoefficients` derives geometric decay, and hence this summability, from a genuine formal analytic series with radius greater than the outer collar radius. `AnalyticFunctionSeries` identifies the actual analytic functions with these coefficient series and their tails on the collar.

`SeriesEnergy` and `PairingSeries` prove convergence of the infinite regular-energy remainder. `InfiniteCollarFamily` handles varying coefficients: its hypotheses are coefficientwise convergence, per-parameter absolute summability, one fixed summable paired-energy majorant, and the range/convergence of the pinching parameter. It derives convergence of the actual integral remainder. A remainder-matrix limit is not supplied as a hypothesis.

`UniformAnalyticBounds` supplies the summability and paired-energy majorant from common geometric coefficient bounds `‖aₙ‖, ‖bₙ‖ ≤ M rⁿ`, with `M ≥ 0` and `0 ≤ r < 1`. Such bounds are sufficient analytic input conditions; establishing them for a constructed geometric plumbing family remains separate.

## Gram normalization and strict positivity

`CollarCoordinateGram` proves, from the actual finite integrals,

\[
\int\left|\sum_jz_j\alpha_j\right|^2=\bar z^{\,T}Gz,
\]

Hermitian symmetry and positive semidefiniteness. The coefficient convention is conjugate-linear in the first index. Consequently the linear-first polarized collar matrix is transposed when it is combined with the conjugate-first patch matrix. This transpose is present in the proofs.

`ThickGram` defines actual patch integrals `∫ star(fᵢ) fⱼ` and proves their convergence from almost-everywhere pointwise convergence and a common bound on a fixed finite-measure patch. It also handles a finite sum of patches. It does not construct geometric charts, their measures or partition weights.

For residues `(r,0)`, the actual collar-plus-patch Gram model satisfies

\[
DHD\longrightarrow\operatorname{diag}(\kappa,b),
\qquad D=\operatorname{diag}((-\log\rho)^{-1/2},1),
\quad\kappa=2\pi|r|^2.
\]

Here the bounded constant is computed rather than unspecified:

\[
b=\pi\sum_{n\ge0}\frac{|a_{1,n}|^2+|b_{1,n}|^2}{n+1}
       +\int|h_{0,1}|^2\,d\mu.
\]

`InfiniteHodgeLimit` proves this for fixed collar coefficients and varying patch functions. `HodgeFamilyLimit` proves the corresponding conclusion for varying collar coefficients using the raw convergence and domination conditions above. Neither receives a normalized Hodge limit as an input. These are theorems for explicitly defined analytic integral models; their identification with a curve's Hodge metric remains a geometric task.

The integral and series energies are nonnegative. If `r ≠ 0` and at least one bounded regular coefficient is nonzero, the two limiting entries are strictly positive. `HodgeFamilyPositive` derives the limiting coefficients' weighted square summability from the raw family conditions under a nontrivial parameter filter. It then proves strict positivity and the inverse symmetric-square limit, without requiring absolute summability of the limiting coefficient norms. This gives an explicit sufficient nondegeneracy test. The test is not necessary: a nonzero thick-patch contribution can also give positivity, but the current strict-positivity lemma does not treat that separate case.

The tensor-quotient convention `(u²,uv,v²)`, with `uv=(u⊗v+v⊗u)/2`, then gives the proved symmetric-square limit

\[
\operatorname{diag}(\kappa^2,\kappa b/2,b^2).
\]

The mixed factor `1/2` is retained. The normalized inverse limit is derived using the proved strict positivity. `CollarHodgeLimit` provides a complete finite-mode version as well.

## Local ramified products

`RamifiedInterpolation` constructs the two affine interpolation polynomials at distinct points, proves their evaluations, and derives the principal-part matrix, a right inverse and its kernel. `RamifiedGerms` computes actual punctured leading limits and meromorphic orders. These are local functions and algebra, not global sections on a genus-two curve.

`RamifiedPullback` computes the derivatives of the branch coordinate `z=w²` and of the deck transformation `w↦-w`. For a coefficient `φ`, the constructed form `φ(w²)dw` changes sign under the deck map, and its square descends locally as

\[
\frac{\phi(z)^2}{4z}\,dz^2.
\]

If `φ` is analytic at zero and `φ(0) ≠ 0`, Lean proves meromorphic order `-1` and leading coefficient `φ(0)²/4`, by actual derivatives and limits. The pole and leading coefficient are conclusions. Global existence of the relevant Prym eigenforms is not proved by this calculation.

`AnalyticEvenDescent` additionally proves the local existence of `φ` from analyticity and actual evenness of the coefficient germ. It uses uniqueness to prove that the odd Taylor coefficients vanish, constructs a series from the even coefficients, proves that its radius is positive, and reindexes convergent sums to identify the actual functions. The differential condition `a(-w)(-1)=-a(w)` supplies that evenness. Thus the local descent is a proved construction, rather than a presumed representation of every anti-invariant analytic germ.

`RamifiedAnalyticDescent` combines this construction with the derivative and meromorphic calculations. Starting with an analytic coefficient germ, actual local deck anti-invariance and `a(0) ≠ 0`, it derives the constructed downstairs analytic coefficient, simple-pole order, nonzero leading coefficient `a(0)²/4`, and the local pullback identity. None of those conclusions is assumed.

## Weighted determinant conclusions remain explicit implications

`WeightedLimits` proves exact covariance of the quotient cometric

\[
Q=AG^{-1}A^*
\]

under arbitrary positive diagonal target weights and an invertible self-adjoint source normalization. From convergent normalized matrices, a positive source limit and a specified invertible limiting minor, it derives the scaled determinant, quotient-norm and logarithmic limits.

`WeightedProfiles` and `WeightedMinors` prove three six-row model profiles. With the auxiliary scale `r=√L`, they are:

| Coordinate profile | Product of target weights | Derived norm scale |
|---|---:|---:|
| `(1,1,1,1,1,r²)` | `r²` | `L` |
| `(1,1,1,r,r,r²)` | `r⁴` | `L²` |
| `(1,1,1,1,r,r²)` | `r³` | `L√L` |

Their selected limiting minors have determinants `uv`, `-2uv` and `t`, respectively. Invertibility follows from the stated nonzero entries (and invertibility of two in the general-ring ordinary calculation). These minors certify rank in the conditional metric theorem; full rank is not merely assumed.

The labels “full Delta0”, “ordinary Delta0” and “Delta1” name the intended geometric applications. The chosen weight profiles, the multiplication-matrix limits, and the identification of their columns with actual global products are **not yet proved for every curve**. In particular, these implications do not establish the three displayed norm scales on the entire corresponding moduli strata.

## Exact remaining geometric work

Three bridges remain open. They are not represented by axiom declarations or by a structure pretending to contain their proofs.

1. **Global sections on the genus-two normalization.** Construct the relevant square-root line bundles and prove the needed evaluation theorem from curve cohomology, Riemann–Roch and duality. The repository has genuine scheme, Čech and projective-space foundations, including projective-line duality, but it does not yet have the required general genus-two Riemann–Roch development. Affine interpolation alone cannot replace this step.
2. **Actual stable families and cover metrics.** Construct the curve and double covers, their holomorphic sections, convergent Laurent expansions, fixed or suitably identified thick patches, and the global decomposition of the Hodge integral. The local analytic theorem requires proofs of its coefficient convergence and domination conditions for these actual families. A finite sum of model patch integrals cannot by itself establish the global metric identity.
3. **Global multiplication and boundary realization.** Identify the stable bicanonical frames, source frames, weight profiles and limiting selected columns. Extend the one-node constructions to deeper strata, mixed separating/nonseparating nodes and arbitrary nonhyperelliptic stable genus-three curves. These identifications are needed before the local matrix conclusions become theorems over the whole compactified moduli space.

Thus the previous normalized-source-Gram hypothesis has now been reduced to, and proved from, explicit analytic function conditions for the local models. The geometric construction supplying those conditions is still missing. This is a concrete strengthening of the foundation, not a claim that the full genus-three theorem is finished.

## Verification

The package contains **214 theorems and 59 definitions in 26 proof modules**, plus its umbrella and exhaustive audit file. The final targeted build completed successfully with **3575 dependency jobs** and no warnings in the new package. All **273 requested axiom receipts** were produced and passed: their dependencies contain no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The package and whole-project forbidden-proof-shortcut source gates also passed.

The reproducible package checks are:

```sh
lake build RequestProject.Parshin.PrymBoundaryAnalytic
lake env lean RequestProject/Parshin/PrymBoundaryAnalytic/Audit.lean > /tmp/prym-boundary-axioms.log
python3 scripts/check_axioms.py RequestProject/Parshin/PrymBoundaryAnalytic/Audit.lean /tmp/prym-boundary-axioms.log
python3 scripts/check_source.py
```

The audit lists every authored theorem and definition in this package. The final counts, build result, source gate, exact axiom receipts and scoped SHA-256 hashes are recorded in `PRYM_BOUNDARY_ANALYTIC.validation.json`. The source scan is supplementary; kernel compilation and the semantic scope described above are separate checks. The build target includes its dependencies, rather than asserting that every unrelated repository target was rebuilt.
