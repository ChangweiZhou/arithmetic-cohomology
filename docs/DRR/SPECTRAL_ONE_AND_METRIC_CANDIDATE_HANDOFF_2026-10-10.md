# DRR gap attack: actual positive degree-one range and spectral norm candidate

**Integrated verification update (2026-10-10):** These sources now pass the full Lean 4.28.0 build and originating-declaration kernel/axiom audit on local main. Receipts are in `verification/main-integration-20261010-round2/`. Draft-status statements below describe the branch handoff before integration; geometric heat-semigroup, operator-trace and Quillen comparison limitations remain.

**Date:** 2026-10-10  
**Work branch:** `codex/drr-spectral-determinant-line-bridge-20261010`  
**Frozen base:** `3bb71859cf82a801c7d6595b9e25213f6393621e`  
**Verification:** **DRAFT / UNCOMPILED**. Neither source has a fresh Lean compiler receipt. This note is not evidence that either proof has passed.

## What is already proved on the frozen base

Do not repeat the established algebra:

- `DRR/HorizontalCube/RelativeRR.lean` establishes genuine relative DRR for arbitrary **finite signed horizontal presentations** (and arbitrary background line) from actual insertion sequences, determinant classes, norms and geometric Serre duality. The existence of such a presentation for every line bundle is *not* a theorem there.
- `DRR/HorizontalIteration/AbsoluteReduction.lean` still requires `hmum : λ(O)^12 = κ · Δ` explicitly; at exponent/word zero this is precisely the independent normalization obstruction.
- `Archimedean/ComplexFibreIntegratedZetaDeterminant.lean` constructs the degree-zero regularized determinant, and `HeatConstructedZetaDeterminantScaling.lean` proves its *spectral* scaling from scaled eigenvalue data.
- `Archimedean/ComplexFibreIntegratedEigenGraphCore.lean` proves graph-norm density of resolvent lifts and density of their derivatives in the *actual closed* Dolbeault image. `ComplexFibreIntegratedPositiveDegreeIsometry.lean` proves a domain-exact positive-eigenspace isometry `T / sqrt λ`, but explicitly does not construct a full degree-one basis or trace.
- `Archimedean/ComplexFibreIntegratedHarmonicOneMetric.lean` proves the weak degree-one quotient/harmonic representative map is a *linear isometry*. Smooth regularity and GAGA comparison are separate.

## New proposed Lean obligations

### 1. `ComplexFibreIntegratedPositiveOneSpan.lean`

For each nonfixed resolvent eigenvector `v_i` (`Rv_i = μ_i v_i`, `μ_i ≠ 1)), the established weak-resolvent equation gives

```text
D(S v_i) = T(R v_i) = μ_i · T(v_i).
```

The repository already proves `μ_i.re > 0`; consequently `μ_i ≠ 0`. Hence rescaling each generator by `μ_i` preserves the linear span. Combining that identity with the existing `complexFibreIntegratedNonfixedResolventBasis_derivative_span_closure` gives the new proposed endpoint:

```lean
complexFibreIntegratedNonfixedDbarBasis_span_closure
```

meaning `closure(span{T(v_i) : μ_i ≠ 1}) = range(T)`, the actual closed degree-one Dolbeault range. This is not asserted for the whole degree-one space; the harmonic summand must be attached separately.

The proof builds domain witnesses using `complexFibreIntegratedResolventHilbertBasis_laplacian`; it does not postulate differentiability of the eigenvectors, regularity or spectral completeness.

**To audit:** compile the new source; inspect the equality between the `T`-domain-dependent vectors and the graph derivative; verify that `map_smul` and the `Subtype.ext` of their domain values elaborate without extra coercions. If this fails, repair the exact coercion, not the mathematics.

### 2. `ConstructedSpectralMetricCandidate.lean`

The new metric on the *modeled* line `AnalyticDetLine := ℂ` is

```text
a_spec = exp[-zetaLogNormCorrection] = exp[-(log det' Δ₀)/2] > 0,
norm_spec(z) = |z| · a_spec.
```

The proposed Lean file constructs `QuillenMetricData` and `AnalyticDetLineData` with this explicit scalar, and states its logarithm as the previously proved convergent finite-part heat integral. This removes an **arbitrary scalar choice from the modeled interface**, not the missing geometry.

**Critical nonimplication:** populating `AnalyticDetLineData.anomaly_relation` by definition proves only a ratio on ℂ. It does **not** identify `norm_spec` with the Quillen norm on a determinant of harmonic/coherent cohomology; nor does it establish Bott–Chern variation or the correct global arithmetic normalization. Its sign is the `quillenMetrizedLine` convention with `logT = zetaLogNormCorrection`; independent analytic conventions must be compared before making a geometric identification.

**To audit:** compile the source, confirm the `complexFibreIntegratedZetaLogNormCorrection_eq_half_logDet` rewrite and `Real.log_exp`; print all endpoint axioms. No new `axiom`, `sorry`, `admit`, or assumed heat continuation has been introduced in these drafts.

## Next actual producer: finish degree-one spectral completion

The proposed span theorem makes a precise next step possible:

1. Define `ψ_i := (sqrt λ_i)⁻¹ T(v_i)` for `λ_i = μ_i.re⁻¹ - 1 > 0`, using the already proved domain-exact positive-eigenspace isometry. Show `⟪ψ_i,ψ_j⟫ = δ_ij` by the literal adjoint identity `⟪Tv_i,Tv_j⟫ = ⟪v_i,T*Tv_j⟫` and the existing resolvent Hilbert basis. Do not infer orthogonality merely from equality of multiplicities.
2. Use `complexFibreIntegratedNonfixedDbarBasis_span_closure` to show the `ψ_i` have dense span in the closed range `range(T)`. Add the genuine degree-one harmonic kernel `ker(T*)` through the existing orthogonal decomposition; establish any required finite-dimensionality before forming its index type. This yields the *actual* degree-one Hilbert basis, not a supplied basis.
3. Show `T*T` and `TT*` have identical positive eigenvalues with multiplicity, and that the constructed degree-one heat trace and positive Dirichlet sum are the same as degree zero. Deduce the degree-one zeta/determinant identity using the already proved uniqueness and finite-part machinery, with zero modes excluded on both sides.
4. Only then identify the analytic determinant **line**, not just its scalar torsion, using harmonic `H⁰/H¹`, cohomology comparison and metric-compatible exterior transports. This is the first point where the spectral candidate can be evaluated against an actual geometric Quillen metric.

## Independent remaining algebraic and arithmetic gates

### Global Mumford normalization

The frozen DRR target is

```text
λπ(L)^12 ≅ O(Δπ) ⊗ <ωπ,ωπ> ⊗ <L,L⊗ωπ^(-1)>^6.
```

Keep the discriminant factor and the **positive** sixth exponent. The class-level relative formula does not imply `λ(O)^12 = <ω,ω> · Δ`.

`Mumford/GlobalMumford.lean` proves descent of a specified generic map from a powered integral isomorphism **provided the scalar is a unit**. This is a nonvacuous descent lemma, not production of the generic geometric map or the powered comparison. `Moduli/MumfordCanonical.lean` proves uniqueness of generators up to sign on a *free-line Weierstrass fixture*; its prose must not be promoted to a theorem for arbitrary stable families. `Moduli/MumfordRigidity.lean` explicitly supplies `τ_can` as an input, so it likewise does not close MUM-glob.

The next Mumford producer must construct an actual generic comparison map and compute its integral section orders along vertical fibres, matching node thickness and residue degree. Then apply generic-section descent **after** showing the comparison scalar is an integral unit, and verify functoriality/coherence.

### GAGA and integral determinant comparison

`GagaComparisonData` in `Archimedean/GagaComparison.lean` still assumes surjectivity in H⁰ and both injectivity and surjectivity in H¹. `IntegralDetData` supplies the lattice-to-ℂ identification and its norm as input. Those are genuine missing maps, not algebraic consequences of a scalar spectral determinant or of `Pic(O_K)` equality.

The critical comparison diagram is:

```text
S6 finite-projective model (integral, torsion retained)
    | coherent cohomology, determinant functor
    v
algebraic H⁰/H¹ ⊗ ℂ  -- actual GAGA isomorphism --> holomorphic H⁰/H¹
                                                 | Dolbeault/Hodge isometries
                                                 v
                                      harmonic determinant line
                                                 | degree-one spectral torsion
                                                 v
                                      geometric Quillen metric
```

For the final arithmetic degree identity, the actual integral lattice must be transported through this diagram with graded/Koszul signs and torsion/Fitting contributions. The norm scalar alone does not do so.

### Bott–Chern / normalized isometry

`QuillenHeatZeta_Lemma6.MetricVariation` retains the anomaly equality as a field. It must be proved from variation of the actual operators and metric data, including the finite-part heat counterterms. Conditional constant ledgers and ratio-of-two-norms uniqueness do not evaluate that anomaly.

## Proof acceptance gate

All commands below are **instructions to run in an environment with pinned Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`**; they were not run when this note was written:

```sh
lake build RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpan
lake build RequestProject.Archimedean.ConstructedSpectralMetricCandidate
```

After successful focused compilation, create a separate `import` audit module with `#print axioms` for the two new endpoints. Verify only `propext`, `Classical.choice`, and `Quot.sound` (or their subsets) appear, record source/import/toolchain hashes, and only then mark the producers checked. Integration into `main` should happen after this gate, independently of later analytic geometric comparisons.

**Status here:** two source drafts committed to an isolated branch, mathematical reductions explicit, no claims of successful compilation, complete DRR, GAGA, Quillen normalization, or MUM-global.
