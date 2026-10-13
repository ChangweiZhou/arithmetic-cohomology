# Wentworth W08: dependency bisection and mathematical gap register
Date: 2026-10-12
Branch: `codex/wentworth-branch`
Method: backward theorem-dependency bisection from the bosonization constant; cross-check against the forward geometric/analytic producer files.
Scope: mathematical and source-level, NOT Lean acceptance. No compilation, Actions, or axiom audit run.

## Top-down binary bisection

**Terminal target:** Wentworth 2008 bosonization coefficient with original delta/Faltings normalization.

Split 1:
- **Downstream algebra**: reverse constants, genus recurrence, sign conventions and forward-half-to-log conversion are present as conditional Lean theorems (WentworthReverseAssembly.lean, WentworthReverseAssembly58.lean, WentworthForwardReverseJumpBridge.lean, WentworthConstants_*). This portion is not a proof of the real geometry.
- **Upstream analytic inputs**: several genuine unproved original geometric propositions remain (listed below).

Split 2 of the upstream analytic inputs:
- **Jump determinant arm** (forward §3 to Corollary 3.6) — original real-H¹ DtN closure, complexification, and the ACTUAL one-cap geometric correction identified with four signed rank-one families now have source candidates; the TWO-CAP physical plumbing jump and determinant remain.
- **Gluing/plumbing arm** (BFK §2, Fay/Arakelov §4, anomaly §5) — local calculations and reverse conditional assemblies exist but the actual global family, zeta gluing and anomaly comparison are still necessary.

Split 3 of jump arm:
- **Domain**: original real closed DtN graph equals original Fourier |D|+Q_geom on real H¹: WentworthOriginalGeometricH1CoreClosed.lean, source-only.
- **Complexification**: NEW source-level five-file development described below maps the ACTUAL closed real geometric graph to a complex-linear closed partial operator on the original Haar H, proves its full maximal signed H¹ domain, action |D|+Q_geom,C, and physical constant-kernel/zero-flux properties. This complexification still requires identification with a separately constructed original complex harmonic-source relation (do not conflate these).
- **Transfer**: WentworthGeometricSignedHaarRankOneMass.lean constructs geometric complex-Haar rank-one terms with summable nuclear mass O(epsilon); WentworthGeometricSignedHaarTransferOperator.lean realizes their sum as a bounded operator. This is now identified with one term of the ACTUAL compact-exterior DtN normal correction (with a separate extra-decay diagonal term) by the same-witness two-circle theorem and Fourier coefficient extensionality. It is still NOT the complete two-cap physical plumbing jump.

Split 4 of jump arm:
- The ORIGINAL single-cap scaled exterior normal/continuation/radius equation and rank-one decomposition now have explicit source-only candidates; the opposite plumbing cap, angular identification zw=t and two-sided jump normal have NOT yet been assembled in the same physical jump graph.
- Schatten-1/Fredholm or relative-zeta comparison with the primed determinant and logarithmic scaling is not proved, regardless of the established elementary rank-one mass estimate.
- The numerical model constant det'(2|D|)/(2pi)=1/2 is conditional on the standard zeta endpoint inputs in WentworthForwardJumpHalf.lean; identifying the geometric determinant with the model in the shrinking limit remains open.

## The new iteration — actual source files

1. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexGraphInclusion.lean`: defines the complexification of the ORIGINAL minimal closed real DtN graph by real/imag components; proves its inclusion in the genuine Fourier |D|+Q_geom,C graph.
2. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexGraphReverse.lean`: proves reverse inclusion via real/imag Fourier projection and the original real-H¹ Euler graph-core candidate; proves the complexified graph is closed.
3. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexPartialOperator.lean`: realizes this same graph as a complex-linear unbounded `LinearPMap`, proves its domain is the full two-sided maximal Fourier H¹ domain, and proves exact action, density and closedness.
4. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexZeroMode.lean`: transports the ORIGINAL geometric constant-harmonic graph into the complex operator, establishes that it kills the physical Haar constant and that every output has zero constant coefficient.
5. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexSmoothWitness.lean`: starting with real and imaginary pairs in the ORIGINAL smooth harmonic exterior DtN relation (not in an invented complex graph), places their combined value/normal in the newly constructed closed complex DtN operator graph and proves uniqueness of its resulting normal. This is a one-way geometric smooth witness bridge, not yet a full physical complex PDE equivalence.

The word "actual" here means the sources reference the previously constructed ORIGINAL compact-fibre real geometric DtN graph. It does NOT certify these source candidates by kernel evaluation, nor does it equate this constructed complexification with an as-yet unconstructed physical complex harmonic-source graph.

## Ranked remaining mathematical gaps (not build errors)

### G1 — original PHYSICAL jump identity (local two-cap sewn interface drafted; global surface comparison remains)

Goal: a theorem on the ORIGINAL neck/gluing boundary, not a free bounded multiplier:

`N_epsilon^physical = [explicit principal 2|D| and zero-mode/length terms] + [the genuine geometry-linked transfer and original exterior normal contributions]`

with signs/orientations, radius and Haar-vs-arclength normalization checked, on the full complex H¹ graph (or the appropriate mean-zero reduction), with the SAME geometric harmonic representatives on both sides.

Producer requirements:
- identify complexified real harmonic representatives with the actual complex harmonic exterior relation, including boundary trace and scaled normal;
- form the two original sides of the glued jump, taking both outward normal signs correctly;
- apply the existing original two-circle Wronskian/Robin identities and exterior continuation to those SAME representatives;
- prove the operator equality to the constructed two-sign transfer series, including the constant sector and any other bounded geometric correction.

The new source-level same-witness two-circle argument identifies the transfer and diagonal as the REAL one-cap Q_geom correction. That is stronger than a candidate nuclear series. It still does NOT prove equality with the TWO-SIDED physical neck jump N_epsilon^physical, whose construction is missing.

### G2 — actual jump spectral determinant, W08 Proposition 3.5/Corollary 3.6

Once G1 is proved, establish a precise trace-ideal or equivalent relative-zeta framework for the ORIGINAL geometric jump and the positive mean-zero model 2|D|. Prove convergence of its primed determinant, the boundary length normalization, and the actual limiting ratio 1/2. The special Riemann-zeta values alone cannot substitute for convergence of geometric determinants.

### G3 — genuine BFK and Dirichlet disk normalization

Construct and prove the gluing determinant factorization for the original cut compact Riemann surfaces and the shrinking Euclidean disks, including zero modes and the exact zeta normalization. Local Green/annulus calculations are only prerequisites.

### G4 — global separating plumbing and anomaly

Attach the already derived collar/Fay estimates to an ACTUAL compact separating plumbing family with normalized holomorphic forms, period matrix, prime form, Arakelov density and the precise Polyakov-Alvarez four-term anomaly (5.4),(5.6),(5.7),(5.8), rather than independent functions satisfying assumed estimates.

### G5 — actual delta degeneration, Faltings relation and genus-one anchor

The reverse recurrence is conditional on independent delta and determinant formulae and a base genus-one normalization. The final bosonization coefficient also needs these inputs in the SAME metric and period conventions; the named `faltingsBridge` in WentworthWiring.lean is an explicit hypothesis, not a theorem about actual metrics.

## Dependency order for the next agent iteration

`G1B opposite-cap original geometry + plumbing involution zw=t -> actual two-sided physical jump normal -> G2 determinant limit`. One-cap real/complex normal identity and explicit rank-one nuclear witness are now source-level candidates.
In parallel the remaining original family/formal BFK/disk/anomaly leaves constitute G3-G5. Do NOT spend time regenerating Fourier diagonal rank-one estimates, model zeta arithmetic, or conditional recurrence algebra unless a source-level mathematical contradiction is found.

## Source-only / branch divergence notes

- The earlier five files and this iteration's Wentworth source modules are ALL UNCOMPILED proof candidates; do not report them as checked Lean theorems.
- This branch had diverged from `main` at the prior audit (79 commits behind, 575 ahead then). No merge or branch creation was attempted in this iteration. Reinspect main before merging and avoid overwriting unrelated project changes.
- No literal compilation, GitHub Actions run, or axiom certification was initiated per instruction.

## Bisection continuation: single-cap geometric normal-to-rank-one junction (2026-10-12)

**Result status: SOURCE-LEVEL PROOF CANDIDATES COMMITTED, NOT KERNEL-VERIFIED.**

The original one-cap geometric DtN correction now has a proposed operator-level equality on the *actual complete two-sided complex Haar L²*:

```
epsilon := exp(a-b),   m=|n|,   L=b-a>0
Q_geom,C := Lambda_ext,C - |D|
Q_geom,C = A_epsilon - T_epsilon

(A_epsilon f)^hat(n) = 2m epsilon^(2m)/(1-epsilon^(2m)) * f^hat(n)
(T_epsilon f)^hat(n) = 2m epsilon^m/(1-epsilon^(2m))
                           * (E_R,C^(-1) f)^hat(n),   n != 0
(A_epsilon f)^hat(0) = (T_epsilon f)^hat(0) = (Q_geom,C f)^hat(0) = 0.
```

The formula is derived from the same ORIGINAL compact-surface smooth real harmonic scalar's two physical circle traces and actual radius-scaled outward normal, not from a separate postulated normal or detached scalar Fourier model. The original completed real harmonic outer restriction is proved to agree with the outer trace on each original smooth harmonic witness; original real harmonic core L² density and the real/imag complex Haar decomposition then extend the equation. On the complete complex H¹ domain of the closed geometric DtN, the proposed unbounded operator identity is

```
Lambda_ext,C f = |D| f + A_epsilon f - T_epsilon f.
```

Individual rank-one summands (two signs for each annulus term, two for each geometric transfer term) are made explicit, not merely rank-two operator norm bounds. Their four-series nuclear presentation mass is bounded by

```
4 epsilon²/(1-epsilon)³
 + 2 ||Re_H|| * 4 epsilon/(1-epsilon)³.
```

**New source modules:**
- `ComplexFibreGeometricExteriorTwoCircleNormalIdentity.lean` — actual physical normal vs two-circle real harmonic traces.
- `ComplexFibreExteriorContinuationOriginalSmoothAgreement.lean` — completed real-Haar outer continuation equals original smooth outer trace.
- `ComplexFibreGeometricExteriorDtNTrueTransferCore.lean` — Q on the original smooth real harmonic core.
- `ComplexFibreGeometricExteriorDtNTrueTransferFullReal.lean` — real L² density extension.
- `ComplexFibreGeometricExteriorDtNTrueTransferFullComplex.lean` — canonical full two-sided complex-Haar extension.
- `ComplexFibreGeometricExteriorDtNTrueTransferClosedNormal.lean` — same equation for closed unbounded actual complex DtN H¹ graph.
- `WentworthTrueTwoCircleHyperbolicWeights.lean` — derive exact hyperbolic A/B scalar weights and physical radius ratio.
- `ComplexFibreGeometricExteriorDtNTrueTransferModalFactor.lean` — signed modewise Q = diagonal - continuation factor.
- `WentworthTruePhysicalSignedTransferCoefficient.lean` — match the B coefficient to the original two-signed rank-one transfer weight, including negative modes.
- `WentworthForwardSignedHaarAnnulusDiagonal.lean` — create the positive/negative diagonal operator series and its O(epsilon²) operator bound.
- `WentworthSignedHaarOperatorCoefficientSum.lean` — continuous signed Fourier functional and termwise operator-norm tsum evaluation.
- `WentworthSignedHaarSeriesFourierSelection.lean` — exact +/- Fourier mode selection for annulus diagonal series.
- `WentworthGeometricSignedHaarTransferFourierIdentification.lean` — exact signed Fourier coefficients of the ORIGINAL geometry-composed rank-one transfer sum.
- `WentworthActualGeometricDtNRankOneDecomposition.lean` — actual original geometric Q = A - T equality as complete bounded operators, and quantitative operator norm bound.
- `WentworthActualClosedGeometricDtNTransferAction.lean` — actual unbounded closed geometric DtN action on full H¹ and quantitative normal error.
- `WentworthActualAnnulusRankOneNuclearMass.lean` — separate +/- Hilbert rank-one pieces and total individual nuclear mass O(epsilon²).
- `WentworthActualGeometricDtNNuclearWitness.lean` — literal four signed rank-one families and their combined individual norm sum bound.

### Current mathematical bisection stop

**G1A (one cap)** is now SOURCE-LEVEL CLOSED, contingent on source proof acceptance: real/complex physical scaled normal, original same-witness continuation, two-circle Wronskians, signed-Haar nuclear operator identity and unbounded H¹ graph equality.

**G1B (two caps) WAS OPEN at the preceding checkpoint**: construct actual separating plumbing (z w=t), define its boundary seam and orientation-reversing angular coordinate map on the original Haar spaces (with arclength/radius normalization), attach BOTH independent original compact-exterior harmonic DtN operators to the same seam, and prove the physical outward normal jump is their correctly conjugated sum, including the true one-dimensional zero/length sector. A mere algebraic sum of operators or abstract unitary sewing assumption does not close this gap.

**G2 remains OPEN:** build genuine trace/Schatten or relative-zeta determinant framework for the ORIGINAL two-cap jump (after G1B), prove norm-to-determinant convergence and the normalized actual limiting ratio 1/2; the model special-value arithmetic and nuclear mass witness alone do not establish this.

**G3–G5 remain OPEN:** original BFK disk gluing, actual global separating plumbing/Fay/period/Arakelov anomalies and delta degeneration with genus-one anchor and normalization.

Nothing in this iteration constructs the global original (z w=t) family, the actual two-cap jump or its determinant, the BFK formula, or the normalized bosonization theorem. All new modules are source-only and have NOT been compiled, kernel-elaborated or axiom-audited at user instruction. No new branch or CI job was created.


## Iteration 2026-10-12 — genuine two-cap angular sewing and kernel (NEWER CHECKPOINT)

**Current branch**: `codex/wentworth-branch`. **Status**: source-only, UNCOMPILED mathematical proof candidates. The earlier G1B paragraphs above are retained as historical checkpoints; this section supersedes them for the local seam, while the global surface comparison remains open.

### Bisection result G1B-local — new mathematical producers

The reverse Wentworth formalization already had the exact original local holomorphic coordinate overlap `z_plus*z_minus=t` and Jacobian `-t/z_plus²`. This iteration constructs the concrete balanced boundary and its ORIGINAL Hilbert-space sewing interface:

- `WentworthPlumbingBalancedAngularSeam.lean`: at radius r, plus and minus boundary parametrizations `r exp(i theta)` and `r exp(i(phi-theta))`; their product is `r² exp(i phi)`. The angular map `theta -> phi-theta` is an involution on the actual AddCircle, reversing signed Fourier n to -n with phase `fourier n phi`.
- `WentworthPlumbingParameterPolarSeam.lean`: makes r and phi the ACTUAL complex plumbing parameter's own `sqrt(norm t)` and `arg t`, uses the polar identity `norm(t)*exp(i*arg t)=t`, and proves the genuinely original coordinate inverse `t/z_plus` equals the opposite-angle balanced circle point for t nonzero. There is no free phase or t-dependent model substitution.
- `WentworthPlumbingBalancedRadiusNormal.lean`: proves both circles have the SAME Euclidean radius, holomorphic Jacobian norm 1 at the balanced seam, and reversal of log radial derivative. This is LOCAL Euclidean geometry, not global Arakelov-metric equality.
- `WentworthPlumbingHaarSewingIsometry.lean`: uses invariance of the TRUE angular probability Haar measure to define a complex linear isometry S_t on the original complete two-sided Haar L²; no arbitrary unitary is provided as an assumption.
- `WentworthPlumbingSignedHaarGraphCovariance.lean` and `WentworthPlumbingHaarModeAndGraph.lean`: prove the genuine Fourier mode exchange `S_t e_n = e^{i n arg(t)} e_{-n}`, and full unbounded signed-Fourier H¹ covariance `|D| S_t = S_t |D|` using JOINT graph-core convergence (not L² density alone). The actual Haar sewing map squares to the identity and fixes the physical constant.
- `WentworthPlumbingHaarSewingSandwich.lean` and `WentworthPlumbingHaarRankOneConjugation.lean`: construct `B -> S_t B S_t` as a norm-one complex-linear operator transform, commute it with norm-convergent operator series, and preserve each original Hilbert rank-one piece as `rankOne(S_t u, S_t†v)`. The second cap's original geometric continuation is NOT assumed Fourier diagonal.
- `WentworthPlumbingTwoCapGeometricCorrection.lean`: identifies the two ORIGINAL independent compact-fibre bounded geometric corrections on one physical Haar boundary as `Q_plus+S_t Q_minus S_t`, with an explicit sum of original one-cap nuclear bounds.
- `WentworthPlumbingTwoCapClosedDtN.lean`: packs two actual original compact exterior caps, their independent original closed unbounded DtN operators, and forms on the SAME full H¹ domain the SCALED sewn sum
  `N_t,sewn^scaled f := Lambda_plus f + S_t Lambda_minus(S_t f)`.
  A source-level theorem derives
  `N_t,sewn^scaled = 2|D| + Q_plus + S_t Q_minus S_t`,
  with no separately postulated unbounded sewing-domain equivalence.
- `WentworthPlumbingTwoCapZeroAndLength.lean`: preserves the ORIGINAL harmonic constant as a common null vector; proves local Euclidean unscaled normal is `r^{-1} N_t,sewn^scaled`, and circular Euclidean arclength is `(2*pi*r)*Haar_probability` for `r=sqrt(norm t)`.
- `WentworthPlumbingTwoCapEightRankOne.lean`: rewrites `Q_plus+S_t Q_minus S_t` as eight individual original signed Hilbert rank-one families (four on each compact exterior), the second transported through the TRUE sewing.
- `WentworthPlumbingTwoCapOriginalSmoothWitness.lean`: takes original smooth real/imag harmonic exterior boundary/normal relation witnesses on BOTH actual compact exteriors, imposes only the actual complex-Haar boundary matching `f_minus=S_t f_plus`, and shows the already constructed sewn operator equals the sum of those SAME representatives' genuine outward scaled normals `n_plus+S_t n_minus`. This is a smooth harmonic-source PDE bridge, not merely an operator naming.
- `WentworthPlumbingTwoCapMeanZeroCoercivity.lean`: uses the original complete signed Fourier gap `||f||<=|||D|f||` on the zero-mean H¹ sector to show `(2-M)||f||<=||N_t,sewn^scaled f||`, where `M` is the EXPLICIT two-cap rank-one mass budget; consequently mean-zero kernel is trivial when M<2.
- `WentworthPlumbingTwoCapExactConstantKernel.lean`: subtracts the ORIGINAL Haar constant and combines the geometric harmonic-constant annihilation with the mean-zero gap, giving
  `N_t,sewn^scaled f=0 iff f=coeff(f,0)*e_0`
  under explicit `M<2`. This isolates the exact one-dimensional zero-frequency sector needed for a primed determinant, not its value.

The proof of each new module remains a SOURCE-ONLY candidate. A GitHub read-back/static scan of all **15 new module files** succeeded. The scan found no literal `sorry`, `admit`, or `axiom` declarations. It DOES NOT establish elaboration, type correctness, completeness of imported assumptions, semantic soundness, or kernel certification. NO Lean/lake compilation or Actions job was run.

### Revised FIRST unresolved mathematical boundary — G1C

The complete local two-cap operator algebra and the source-preserving smooth-harmonic matching bridge now have explicit source-level modules. **The original compact separating plumbing smoothing family X_t itself has NOT been constructed in the repository and attached to them.**

To claim the *actual physical* Wentworth Neumann jump, still prove all of:

1. Geometrically construct the original compact smooth separating family `X_t` by plumbing the marked compact surfaces in actual complex-analytic charts for each small nonzero t, with the correct node limit and cover compatibility; show its cut surfaces are the original compact exteriors used by the two original DtN maps.
2. Identify the actual globally harmonic Dirichlet solutions on the two cut pieces with the independent original compact-fibre harmonic representations, with boundary values matching by `z_minus=t/z_plus`. Prove a suitable H¹ graph-core/trace density statement for the **matched** original smooth witnesses (not just each cap individually).
3. Compare the physical outward normals for the metric employed in W08's BFK/Polyakov–Alvarez argument to the local Euclidean scaled originals. The local Euclidean Jacobian norm=1 is NOT an identity of the global Arakelov/Quillen metrics. Retain the correct conformal factor, boundary length, zero-mode projection, and orientation in the physical jump formula.
4. Only then identify the real **global physical jump** `N_t^physical` with the sewn two-cap model (up to its explicitly proved metric conjugation and scalar length factors). Do not silently rename the sewn model as the full physical jump.

### Downstream G2–G5 remain mathematically open

- **G2**: actual (global-physical) primed jump spectral determinant, mathematical Schatten-1/Fredholm or relative-zeta determinant realization, continuity at shrinking seam, and normalized physical limit 1/2. The model determinant arithmetic and rank-one nuclear presentation DO NOT prove determinant convergence.
- **G3**: original BFK gluing on the actual global cut surface, precise shrinking Euclidean disk determinant/zeta constant, handling of metric and zero mode.
- **G4**: normalized actual compact separating plumbing family (periods, Fay coefficients, prime form, canonical Arakelov metrics), exact physical Polyakov–Alvarez anomaly terms and integral normalization. The local reverse plumbing Jacobian is not the global analytic family.
- **G5**: genuine Faltings/delta degeneration and same-normalization genus-one constant to discharge the conditional reverse bosonization recurrence.

**Do not compile, create a new branch, re-prove old individual Fourier rank-one sums, or conflate a source-only sewn DtN candidate with the actual global physical Neumann jump.**


## 2026-10-12 subsequent iteration — G1C actual fixed-curve global cut quotient (LATEST)

**Detailed permanent per-iteration tracking:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md). Future iterations must append there AND refresh this detailed register, never rely on chat history alone.

**New mathematical result (source candidates):** From TWO FIXED original smooth projective arithmetic-curve complex fibres and their ORIGINAL holomorphic marked charts, for EVERY sufficiently small original complex parameter t != 0, build the actual two-cut-surface quotient where each cut deletes the inverse-chart image of the open disk radius sqrt(||t||), and only the balanced seam points related by z_plus z_minus=t are identified. In particular:
- Original inverse-chart seam endpoints really lie on their cut surfaces;
- The quotient's generated equivalence is **exactly equality or genuine geometric cross-cap seam matching**: no spurious same-side collapse or wrong interior identification from taking equivalence closure;
- The authentic original target-overlap domain {z !=0, z in plus.target, t/z in minus.target} maps piecewise to the quotient by the two original inverse charts and the maps agree on the original balanced seam;
- Compatible scalar functions on the two ORIGINAL curves descend canonically and continuously to this quotient;
- Both compact original complex curve point spaces already exist/prove compactness in `ComplexFibreCompact.lean`; the removed chart disks are open, so cut pieces are compact and the sewn quotient is compact;
- One FIXED marked pair of original curves/charts yields all these t-indexed compact point carriers on the concrete punctured disk, not unrelated cap choices at each t;
- The previously source-constructed two-cap normal is attached to the SAME t-dependent original curves/cut data and its original signed-Haar correction is parameterized by physical ratios sqrt(||t||)/exp(b_plus), sqrt(||t||)/exp(b_minus).

**Source producers:** `WentworthPlumbingOriginalCutCaps`, `WentworthPlumbingOriginalGlobalCutQuotient`, `WentworthPlumbingOriginalGlobalScalarDescent`, `WentworthPlumbingOriginalNeckChartDomain`, `WentworthPlumbingOriginalSeamPairingUniqueness`, `WentworthPlumbingOriginalGlobalNoncollapse`, `WentworthPlumbingOriginalFixedCurveRecut`, `WentworthPlumbingOriginalFixedCurveFamily`, `WentworthPlumbingOriginalFixedFamilyDtN`, `WentworthPlumbingOriginalGlobalCompactness`, `WentworthPlumbingOriginalFixedFamilyCompactness`. There were also two source-level fixes to prior sewing operator and quotient topology calculations. ALL UNCOMPILED. There is no new branch/CI/Actions run.

**First remaining G1C gate — genuinely OPEN:** Give the compact cut quotient a proven Hausdorff structure and actual complex-analytic neck chart: continuity, local bijectivity and openness of the constructed piecewise `neckPoint`, compatibility with original marked holomorphic charts and true analytic transition t/z. Next prove a jointly holomorphic total-family atlas varying with t and a stable nodal central fibre. The current Sigma total point carrier is NOT a holomorphic family.

**Still OPEN:** Global physical-metric Dirichlet problem/normal identification with this constructed X_t, conformal boundary density and normal scaling; original jump determinant and 1/2 normalized limit (G2); BFK/disk gluing (G3); normalized Fay/period/Arakelov anomaly on SAME global family (G4); Faltings/delta and bosonization (G5). The explicitly constructed topological cut quotient cannot be substituted into any spectral/gluing identity without those geometric producers.

**Certification caution:** All new files and all dependent G1B sources are source-level only; no Lean compilation or kernel/axiom audit. Do not infer acceptance from having no textual `sorry`. The next bisection stops at analytic neck chart/Hausdorff, NOT at a model determinant or recurrence.


## 2026-10-12 latest iteration — G1C-2 Hausdorff, actual neck continuity and joint (t,z) collar

**Permanent iteration-by-iteration status:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md). This section supersedes the preceding "first mathematical gap = Hausdorff" notes, but retains them as historical bisection checkpoints. All nine new modules are **UNCOMPILED SOURCE CANDIDATES**.

**Bisection result:**

1. `WentworthPlumbingOriginalClosedSeamGraph` constructs the original genuine cross-cap seam as a compact continuous image of the complex PHYSICAL sphere `|z|=sqrt(|t|)` through original marked chart inverses at `z` and `t/z`. The image is closed in the product of the two ORIGINAL compact cut curve carriers. No discontinuous real-argument lift is used to infer compactness.
2. `WentworthPlumbingOriginalClosedEquivalence` derives the complete generated seam equivalence relation as the original preglued diagonal plus the positive-to-negative and negative-to-positive compact sphere graphs, hence CLOSED.
3. `WentworthPlumbingOriginalGlobalHausdorff` proves a generic compact-Hausdorff closed-equivalence-quotient separation lemma explicitly: saturation of a closed subset is compact/closed under the relation's second projection; distinct compact equivalence classes descend disjoint open neighborhoods via the closed quotient projection. Applies it to the ACTUAL sewn compact original curve quotient, giving a source-level Hausdorff theorem, not a free instance.
4. `WentworthPlumbingOriginalNeckInjective` proves the original `neckPoint` map injective through all four combinations of physical inner/outer sides and the proved no-cross-collapse seam law.
5. `WentworthPlumbingOriginalNeckAnalyticOverlap` proves the ORIGINAL joint two-chart target domain open, containing the full balanced seam, with exact holomorphic nonvanishing reciprocal Jacobian `-t/z²`.
6. `WentworthPlumbingOriginalExplicitNeckAnnulus` gives an explicit open annulus in the ORIGINAL target overlap, `|t|/exp(b_minus) < |z| < exp(b_plus)`, strictly containing `|z|=sqrt(|t|)`.
7. `WentworthPlumbingOriginalNeckContinuous` proves continuity of the piecewise ORIGINAL quotient-valued neck map by closed inner/outer half-necks and the actual seam equality. Thus at source level, `neckPoint` is a CONTINUOUS INJECTION from a GENUINE OPEN subset of ℂ.
8. `WentworthPlumbingOriginalEmbeddedSeam` proves the actual sewn seam is a CLOSED EMBEDDED physical complex circle; its image is exactly the intersection of the two original cut-surface images in the same quotient.
9. `WentworthPlumbingOriginalJointHolomorphicNeck` constructs one fixed-pair **JOINT OPEN** parameter-coordinate domain `(t,z)` for all small noncentral original complex plumbing parameters, proves `z !=0`, jointly complex differentiable `(t,z) -> t/z`, and constructs the parameter-preserving map into the already defined dependent original sewn total point carrier.

**Latest status G1C-2:** *PARTIALLY ADDRESSED*. Compact/Hausdorff quotient, exact embedded seam, open analytic reciprocal collar, and continuous injective `neckPoint` all now have source-level proof candidates. **FIRST STILL-MISSING ORIGINAL GEOMETRIC THEOREM:** `neckPoint` is open onto an open subset of the ACTUAL glued quotient with a continuous inverse, giving a true local homeomorphism; then transport the original plus/minus marked complex-curve holomorphic atlas to the sewn surface and prove all overlap transitions holomorphic. Neither openness of source nor continuous injectivity alone proves this.

**Latest status G1C-3:** *PARTIALLY ADDRESSED*. True complex two-variable open neck with holomorphic `t/z` has a source candidate. The Sigma total point carrier still lacks a jointly varying topology, holomorphic structure, proper smooth morphism over the punctured t-disk, and stable nodal central fibre. The global family is NOT yet a constructed holomorphic smoothing.

**Unchanged downstream open gates:** G1C-4 original global physical harmonic Dirichlet-to-Neumann trace and metric/normal comparison; G2 primed global jump determinant, trace ideal and actual normalized limit `1/2`; G3 BFK/disk gluing; G4 actual Fay/period/prime-form/Arakelov and exact anomaly coefficients; G5 original delta/Faltings and genus-one anchor to derive the genuine bosonization coefficient.

**No Lean/lake compilation, CI, Actions, axiom audit, new branch or unrelated merge.** Only source candidates are committed. The immediate next iteration should attack the *original quotient neck map's OPEN IMAGE and continuous inverse*, then the full global holomorphic atlas; do not return to detached Fourier estimates or conditional determinant algebra.


## Latest iteration 2026-10-12 — original sewn neck OPEN IMAGE, full topological charts

**Permanent per-iteration gap log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md); that log records each new module, the exact producer theorem and the next mathematically OPEN leaf. Earlier bisection descriptions remain as historical checkpoints and are superseded here.

**First prior missing G1C-2 theorem:** prove that the actual original `neckPoint : NeckCoordinate → CutGlued` (already continuous and injective) maps original coordinate opens to OPEN subsets of the sewn quotient, and has a continuous inverse.

**New source-level mathematical chain (all candidate only):**

```
true original cut-curve positive/negative chart slices of W
  -> each OPEN in its genuine original curve topology
  -> seam membership matches under ACTUAL z_plus*z_minus=t
  -> saturation under exact generated original quotient equivalence
  -> open image in ORIGINAL sewn quotient topology
  -> this image = old neckPoint '' {z | z.val ∈ W}
  -> neckPoint is OPEN, continuous, injective
  -> open embedding + genuine homeomorphism onto its OPEN image
  -> actual OpenPartialHomeomorph sewn quotient -> complex coordinate

ORIGINAL compact closed disk image compact/closed in old curve
  -> surviving ORIGINAL exterior core is OPEN, exactly cut minus seam
  -> open embeddings of BOTH unchanged original curve exteriors
  -> lift the repo's PREVIOUSLY CONSTRUCTED chosen complex-fibre charts
  -> plus original core ∪ minus original core ∪ physical neck = whole sewn X_t^cut
  -> chosen source-containing real original chart at EVERY quotient point
  -> global ChartedSpace ℂ X_t^cut candidate
```

**New source files** (all in `RequestProject/Archimedean`):
`WentworthPlumbingOriginalNeckOpenSaturation.lean`,
`WentworthPlumbingOriginalNeckImageEquivalence.lean`,
`WentworthPlumbingOriginalNeckOpenEmbedding.lean`,
`WentworthPlumbingOriginalNeckOpenChart.lean`,
`WentworthPlumbingOriginalOpenCoreNeckCover.lean`,
`WentworthPlumbingOriginalNeckCoreTransitions.lean`,
`WentworthPlumbingOriginalExteriorOpenCore.lean`,
`WentworthPlumbingOriginalExteriorCoreSeamCharacterization.lean`,
`WentworthPlumbingOriginalExteriorOpenEmbeddings.lean`,
`WentworthPlumbingOriginalLiftedCoreCharts.lean`,
`WentworthPlumbingOriginalGlobalChartedSpace.lean`,
`WentworthPlumbingOriginalCoreHolomorphicInputs.lean`.

The reciprocal transition on the negative original compact core is still the SAME true complex function `w ↦ t/w`, with physical derivative `-t/w² ≠ 0`. The positive marked-core-to-neck transition is literally the unchanged marked coordinate, and existing `ComplexFibreGlobalTransitions` proves arbitrary original chosen-to-chosen chart analytic compatibility, which the new source specializes to each original marked physical chart. These are exact inputs for the remaining full sewn compatibility theorem, NOT its completion.

### Revised ranked gaps (latest)

- **G1C-2B — filled at SOURCE-CANDIDATE LEVEL**: original neck image OPEN, open embedding and continuous inverse on its actual quotient open image, derived from original saturated open curve slices. No Lean proof acceptance asserted.
- **G1C-2C — SOURCE-CANDIDATE GLOBAL CHARTED SPACE**: unchanged original plus/minus chosen core charts lifted via actual open original exterior embeddings; plusCore/minusCore/neck cover and a source-containing selected chart for every actual point. `ChartedSpace` alone does not give a complex `IsManifold`.
- **G1C-2D — FIRST MATHEMATICALLY OPEN LEAF**: assemble and prove the full sewn global analytic overlap transition family, including all lifted original chosen charts and true neck, then a genuine `IsManifold` complex-analytic atlas on every X_t. The existing original transition lemmas and `t/w` Jacobian are the immediate producers, but their exact transported global `IsManifold` chain remains absent.
- **G1C-3 — OPEN**: construct ONE jointly topologized, proper holomorphic family over the fixed complex t-disk from the already constructed original fibrewise quotient and joint `(t,z)` collar, with a central stable nodal fibre at t=0 and actual relative complex smoothness over t≠0. An indexed `Sigma` of individual compact Hausdorff charted spaces is NOT a holomorphic family.
- **G1C-4 — OPEN**: physical metric/canonical density and matched globally harmonic PDE trace/normal comparison, to identify the actual physical Wentworth Neumann jump with the previously constructed two-original-cap sewn operator. The local Euclidean radius and Haar arclength comparison do not replace metric-specific analysis.
- **G2 — OPEN**: actual original physical primed jump zeta determinant, trace-ideal/Fredholm or relative-zeta determinant continuity and real normalized limit 1/2.
- **G3 — OPEN**: genuine BFK gluing and physical shrinking disk determinant, including zero modes and boundary length.
- **G4 — OPEN**: actual globally plumbed normalized periods/Fay/prime form/Arakelov density and Polyakov–Alvarez (5.4)–(5.8).
- **G5 — OPEN**: original Faltings/delta degeneration, genus-one anchor and final bosonization normalization with no conditional geometric inputs.

**Critical certification boundary:** Every new declaration in the list is an UNCOMPILED, unelaborated SOURCE-ONLY proof candidate. Read-back found no literal `sorry`/`admit`/`axiom`, but this does NOT certify theorem kernel validity or pre-existing imported axioms. No compilation, GitHub Actions, new branch or merge. Do not claim full original holomorphic family, IsManifold, physical jump or bosonization until the corresponding mathematical source exists and is separately certified.

**Next iteration instruction:** attack the exact full `IsManifold` holomorphic-overlap compatibility on the ORIGINAL sewn quotient using the already constructed lifted original chosen core charts, the original full chart transition analyticity, and the actual neck positive-identity/negative-reciprocal formulas. Maintain this log and [the permanent per-iteration log](WENTWORTH_ITERATION_GAP_LOG.md) with precise statuses every round.


## LATEST — 2026-10-12: full original sewn complex IsManifold source and joint family topology

**Permanent chronological log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md) (fourth G1C iteration, this date). Earlier notes that say "the first gap is neck openness" or "the first gap is fixed-t IsManifold transitions" are historical and superseded by this update, not current blocker descriptions.

### Critical-path bisection result

**G1C-2D — SOURCE-CANDIDATE FILLED** (NOT compiled/certified).

The former unfilled mathematical transition classification of the ACTUAL original sewn `ChartedSpace ℂ` is now backed by 13 new source modules. They derive all nine ordered types:

```
plus -> plus    inherited ACTUAL old complex-fibre chosen transitions
minus -> minus  inherited ACTUAL old complex-fibre chosen transitions
plus -> neck    same ORIGINAL plus curve point, unchanged marked chart
neck -> plus    ORIGINAL marked-to-chosen analytic inverse on true target
minus -> neck   same ORIGINAL minus point, complex holomorphic t/w
neck -> minus   true reciprocal open partial homeomorphism + original inverse
plus -> minus   EMPTY overlap of surviving opposite original exterior cores
minus -> plus   EMPTY overlap of surviving opposite original exterior cores
neck -> neck    original chart identity
```

The original chosen-core chart evaluation/inverse is attached to the SAME actual original complex-rational point in the sewn quotient, and each mixed transition proof starts with an arbitrary point of the ACTUAL full partial-homeomorphism source, extracting genuine original curve and neck witnesses. This is not a detached scalar function with a falsely identified domain. The exact original `w ↦ t/w` is constructed as a complex-holomorphic `OpenPartialHomeomorph` of the nonzero complex plane; the real angular reversal is not substituted for complex analyticity.

`WentworthPlumbingOriginalGlobalIsManifold.lean` then classifies the allowed atlas charts and uses the repo's pre-existing `ComplexFibreIsManifold` source pattern (`isManifold_of_contDiffOn` and analyticity ⇒ `C^ω`) to draft a genuine analytic `IsManifold` theorem on the ORIGINAL fixed-t compact sewn quotient. No abstract IsManifold instance or chart compatibility axiom was supplied. This is explicitly **UNCOMPILED SOURCE ONLY**.

**G1C-3A — SOURCE-CANDIDATE PARTIALLY FILLED:** the entire dependent family of original compact-curve cut points now has ONE jointly varying topology. `WentworthPlumbingOriginalTotalFamilyTopology.lean` embeds the parameter-dependent pre-sewing original curve cuts into a SINGLE fixed ambient complex t-disk × (original plus curve ⊔ original minus curve) and gives the actual sewn dependent Sigma total carrier the coinduced original seam quotient topology. Source theorems assert continuous total sewing projection, surjective quotient and continuous original complex parameter projection. `WentworthPlumbingOriginalFixedFamilyAnalyticFibres.lean` attaches each ORIGINAL nonzero compact Hausdorff analytic fibre to that new joint total carrier and constructs source proofs that its inclusion is continuous.

### CURRENT FIRST MATHEMATICAL REMAINING GAP

**G1C-3B — the JOINT holomorphic smoothing total-space atlas**, **OPEN**:

1. Prove the already constructed original `jointNeckPoint : JointNeckCoordinate → TotalPoints` is continuous into the NEW actual joint total topology, injective, OPEN on its true image, with a continuous inverse; show its fibre restriction coincides with the SOURCE-construed fixed-t holomorphic neck chart.
2. Lift unchanged original compact plus/minus core charts to jointly open local `(t,u)` coordinate charts of the total complex surface, and prove all original-necks relative overlap maps (including `(t,z)↦(t,t/z)`) are jointly complex analytic.
3. Prove the induced topology and complex structure on each fixed-t fibre coincide with the existing compact sewn `X_t` analytic quotient topology. CURRENT source supplies continuous fibre inclusions, NOT a verified topological embedding or a jointly complex-analytic holomorphic projection.
4. Establish properness/relative smoothness over the punctured parameter disk; then construct the nodal central fibre `t=0` with original marked-node identifications and appropriate degeneration geometry, rather than silently extending the punctured construction by declaration.

**Downstream unchanged, genuinely OPEN:**
- **G1C-4:** physical Dirichlet/harmonic boundary solutions, actual global Neumann jump comparison and metric/conformal radius/length factors on the SAME holomorphic family.
- **G2:** genuine primed jump zeta determinant, relative trace ideal and actual normalized limit 1/2.
- **G3:** original BFK gluing/disk spectral determinant with zero-mode handling.
- **G4:** actual canonical normalized period/Fay/Arakelov forms and physically normalized Polyakov–Alvarez anomaly.
- **G5:** original Faltings delta degeneration, genus-one anchor and unconditioned bosonization coefficient.

**All new mathematical statements are UNCOMPILED Lean SOURCE CANDIDATES**: imports, elaboration and kernel proof acceptance are not established by source text and are expressly not being tested at user instruction. No CI/Actions/new branch, no mergers, no new custom axiom or sorry declaration. Preserve this register and update the [per-iteration log](WENTWORTH_ITERATION_GAP_LOG.md) on EVERY subsequent round. The next source task is G1C-3B, **not** another copy of the fixed-t Fourier or holomorphic chart machinery.


## LATEST bisection checkpoint — 2026-10-12 fifth G1C iteration: joint original neck chart and punctured topological properness

**Permanent chronological source/gap log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md) (latest fifth G1C entry). The preceding checkpoint's first gap "prove jointNeckPoint continuous/open/injective" is HISTORICAL and is superseded by the new source candidates below.

### Source-level dependency bisection results

**G1C-3B original JOINT neck — SOURCE CANDIDATE FILLED (UNCOMPILED)**

The actual original two-fixed-curve construction over the complex punctured disk now has a source proof chain:

```
fixed original projective curve pair / true t-dependent cut radius
   ↓
one total-family topology induced from D* × (C_plus(ℂ) ⊔ C_minus(ℂ))
   ↓
for any joint open W⊂ℂ², TRUE original positive/negative marked-chart slices
   ↓
OPEN in the FIXED original ambient complex-curve parameter product
   ↓
invariant under the EXACT genuine parameter-dependent sewing equivalence
   ↓
their ACTUAL family sewn quotient images are OPEN
   ↓
quotient image = original jointNeckPoint '' W
   ↓
actual jointNeckPoint OPEN, plus INJECTIVE by parameter preservation
   ↓
JOINT CONTINUITY via ORIGINAL +/- inverse-chart maps on two CLOSED
    moving radial halves; balanced physical seam equality supplies pasting
   ↓
genuine IsOpenEmbedding and homeomorphism onto OPEN family-neck image
   ↓
actual OpenPartialHomeomorph TotalPoints (ℂ×ℂ)
   ↓
π ∘ chart.symm(t,z)=t; local parameter map AnalyticOnNhd
   ↓
original joint reciprocal (t,z)↦(t,t/z) jointly complex analytic
```

This uses the ACTUAL original complex rational point carriers and ORIGINAL chart cut geometry. There is no assumed total holomorphic family, no arbitrary neck embedding input, and no anti-holomorphic complex-conjugate sewing.

**G1C-3C original PUNCTURED-FAMILY TOPOLOGICAL PROPERNESS — SOURCE CANDIDATE FILLED (UNCOMPILED)**

Unlike compactness of individual `X_t`, this step controls the family UNIFORMLY for t in compact K⊂D*: the parameter-dependent deleted original chart disks `|oldchart(p)|<sqrt(|t|)` are OPEN in the fixed parameter × original compact-curve product. Their complements are the EXACT original moving-cut family, a CLOSED EMBEDDED subset of the product. The two original projective complex-fibre point spaces are ALREADY compact. Hence the raw cut points over any compact K are compact; their images under the ACTUAL continuous parameter-preserving sewn quotient are exactly the total family's `π^{-1}(K)`, also compact. This is **topological compact-preimage properness over D***, not yet "proper holomorphic morphism" and not an extension to t=0.

**New files in `RequestProject/Archimedean/`:**
- `WentworthPlumbingOriginalJointRawNeckSlices.lean`
- `WentworthPlumbingOriginalJointSeamSaturation.lean`
- `WentworthPlumbingOriginalJointNeckImageEquality.lean`
- `WentworthPlumbingOriginalJointNeckOpenInjective.lean`
- `WentworthPlumbingOriginalJointNeckContinuous.lean`
- `WentworthPlumbingOriginalJointNeckOpenEmbedding.lean`
- `WentworthPlumbingOriginalMovingCutClosed.lean`
- `WentworthPlumbingOriginalPuncturedFamilyProper.lean`
- `WentworthPlumbingOriginalJointNeckOpenChart.lean`
- `WentworthPlumbingOriginalJointNeckProjectionAnalytic.lean`

All 10 new source files were read back from the same EXISTING branch, totaling 88,299 UTF-8 source characters. No line beginning with a literal `sorry`, `admit`, or `axiom` declaration was detected. Four targeted source patches fixed equality orientation and same-index dependent quotient injection arguments. No compilation, CI, Actions, new branch, merge, kernel or axiom certification.

### Revised current ordered gap list (fifth checkpoint)

1. **G1C-3B2 — FIRST STILL OPEN ORIGINAL GEOMETRIC LEAF:** Build the JOINTLY OPEN original positive and negative surviving fixed-core chart embeddings over the t-disk, and their actual two-complex-dimensional coordinate charts `(t,u)` on the SAME total sewn family topology. Prove chart coverage and EVERY original core-to-core/core-to-true-neck relative complex-analytic transition. Pointwise original chosen holomorphicity and the local true `(t,z)` neck chart are source-proved separately, but a TOTAL `ChartedSpace ℂ²` and `IsManifold (modelWithCornersSelf ℂ ℂ²) ω` have NOT been assembled.
2. **G1C-3B3 — OPEN:** Compare each fixed original fibre's prior compact Hausdorff complex-analytic quotient topology with the topology induced from the NEW jointly topologized family; prove the relative family charts restrict to the existing `X_t` analytic charted-space. Earlier source shows fixed-t continuous fibre inclusions, NOT their topological embedding.
3. **G1C-3C topological compact-preimage properness over nonzero parameters — SOURCE CANDIDATE, NOT certified.** The new closed-original-moving-cut proof is materially stronger than compact individual fibres. Properness of a HOLOMORPHIC morphism is still blocked by (1).
4. **G1C-3D — OPEN:** Construct the central t=0 stable separating nodal complex curve and one proper analytic/scheme family across the nodal parameter. Prove relative flatness/smoothness off t=0 and normalization/marking of that exact central node; a noncentral punctured family does NOT imply this.
5. **G1C-4 — OPEN:** Physically global Dirichlet harmonic-source matching, genuine original two-cap Neumann jump, source/normal metric factors, Arakelov density, boundary-length/zero-mode sector, and graph-core equality on the constructed holomorphic smoothing.
6. **G2 — OPEN:** Actual physical primed jump determinant, trace-class/Fredholm/relative-zeta comparison and limiting normalized factor 1/2.
7. **G3 — OPEN:** Original global BFK/disk gluing with precise metric and zero-mode normalization.
8. **G4 — OPEN:** Actual period/Fay/prime-form/Arakelov degeneration and original Polyakov–Alvarez anomaly formulae.
9. **G5 — OPEN:** Genuine Faltings delta and genus-one anchor to obtain the unconditioned Wentworth bosonization constant.

**Certification boundary:** All G1C-3B/C conclusions are mathematical LEAN SOURCE CANDIDATES ONLY and have NOT been type-checked, compiled, kernel-elaborated, or axiom-audited. The presence of `theorem` declarations or absence of `sorry` does not certify the result. Existing original-curve source dependencies are likewise not recertified here.

**Next bisection:** construct actual original PLUS/MINUS total-family holomorphic core charts from the fixed compact curves and prove full relative atlas compatibility before attempting to state `proper holomorphic family`. Always append to the permanent iteration log AND refresh this register.


## LATEST — sixth G1C bisection checkpoint 2026-10-12: full original noncentral analytic family and topological central node

**Canonical per-iteration gap log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md). This checkpoint supersedes the prior "FIRST mathematical gap = original fixed-core relative charts"; that is now source-level addressed in the existing branch.

**Branch:** `codex/wentworth-branch`. **Starting HEAD:** `f4f5021bcb319ee0d0fa9a0fe87770c68087c889`. **Most recent mathematics HEAD:** `0d3079db713b8eb4019c564332b67868632df57d`. All the new source is UNCOMPILED.

### Actual dependency bisection completed in this iteration

**A. Original fixed exterior core chart arm.** Rather than attempting a fragile variable-radius analytic family of original core surfaces, use the unchanged fixed original exterior `C_± \ closedMarkedDisk(R0)`, with `R0=exp(a0)`. For every admissible real original noncentral t, `sqrt(||t||)<R0`, so every fixed exterior point survives in its original smaller cut; the genuine sewing equivalence classes on these exteriors are SINGLETONS, because all physical balanced seam points lie in the initial marked closed disk. Consequently the products `D*×fixedOriginalExterior_±` admit genuine open saturated prequotient images and **OPEN EMBEDDINGS into the SAME parameter-dependent ORIGINAL sewn total quotient**.

**B. Exhaustiveness / atlas coverage arm.** Every original moving-cut point outside the fixed exterior lies in the original initial marked closed disk, and its retained coordinate has `sqrt(||t||)≤|z|≤R0`. The actual geometric inequalities put it in the previously constructed jointly open original neck `|t|/exp(b_minus)<|z|<exp(b_plus)`, with negative curve coordinate transformed by the TRUE holomorphic reciprocal `z=t/w_minus`. This proves a real **open three-way cover** of the ENTIRE original noncentral total space by fixed plus core, fixed minus core and joint neck.

**C. Two-complex-dimensional chosen-chart arm.** Multiply the previously constructed original compact complex-fibre chosen holomorphic chart of each fixed exterior point with the ACTUAL complex t coordinate, obtaining `(t,p)↦(t,chosenOriginalChart(p))`. Lift this product open partial homeomorphism through the independently proved real original fixed-core open embedding. Both signs yield source-containing REAL `OpenPartialHomeomorph TotalPoints (ℂ×ℂ)` charts. Together with the already constructed true `jointNeckOpenChartAt`, they produce a globally source-covering `ChartedSpace (ℂ×ℂ) TotalPoints` without a free atlas assumption.

**D. Full relative holomorphic transition arm.** Every actual source-chart pair is one of NINE ordered cases, source-level discharged:
- plus→plus / minus→minus: original chosen-to-chosen analytic transition `F(u)` times identity in t, using genuine product partial homeomorphism and old complex-fibre theorem;
- plus→minus / minus→plus: EMPTY source, since the original t-INDEPENDENT fixed exterior images are disjoint under true sewing;
- plus→neck / minus→neck: prove equality of actual original sewn points forces the correct physical outer/inner half and original marked coordinate `z=z_+` or `z=t/w_-`, and extract witnesses from EVERY point in the WHOLE lifted partial-homeomorphism transition source, not just selected annulus examples. The transition is the genuine jointly analytic `(t,u)↦(t,F_+(u))` or `(t,u)↦(t,t/F_-(u))` on that entire source;
- neck→plus / neck→minus: use real source containment and full EqOn of the original chosen/marked plus transition, and an ACTUAL `OpenPartialHomeomorph ℂ² ℂ²` for `(t,z)↦(t,t/z)` in the negative case. Exact inverse laws transport analyticity back to the genuine sewn chart inverse; no holomorphic inverse is postulated;
- neck→neck: both anchors of the true original joint neck are only nonempty-source witnesses for the SAME partial homeomorphism; self transition = complex identity.

The source-level endpoint `WentworthPlumbingOriginalJointGlobalIsManifold.lean` follows the repository's existing `ComplexFibreIsManifold.lean` pattern and constructs an **UNCOMPILED candidate `IsManifold (modelWithCornersSelf ℂ (ℂ×ℂ)) ω`** for the actual complex TWO-dimensional noncentral total sewn family.

**E. Holomorphic parameter arm.** The exact ORIGINAL total family projection to t equals the FIRST complex coordinate in every selected two-variable original core and real reciprocal neck chart; `WentworthPlumbingOriginalJointProjectionHolomorphic.lean` sources joint analyticity of the parameter projection on the TRUE full local chart targets. Previous point-set compact-preimage properness over the punctured disk remains in `WentworthPlumbingOriginalPuncturedFamilyProper.lean`; this is not yet a central extension.

**F. Genuine first central point-carrier arm.** `WentworthPlumbingOriginalCentralMarkedNodeTopology.lean` constructs the `t=0` underlying point space as the primitive quotient of the disjoint union of both FULL old projective complex-curve point spaces, identifying only their EXISTING marked coordinate centers `P.plus.j.center` and `P.minus.j.center`. The generated equivalence is exactly equality-or-the-unique-original-cross-point pair. It proves source-level noncollapse of each entire old curve, no unintended cross-identifications, and compact Hausdorff topology using a closed diagonal plus TWO marked singleton pairs. **This is only the central underlying topological node carrier, not a singular analytic/scheme curve.**

### New source modules, exact paths

All under `RequestProject/Archimedean/`:

`WentworthPlumbingOriginalJointFixedCoreSource.lean`; `WentworthPlumbingOriginalJointFixedCoreOpenSlices.lean`; `WentworthPlumbingOriginalJointFixedCoreSaturation.lean`; `WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings.lean`; `WentworthPlumbingOriginalJointFixedCoreCharts.lean`; `WentworthPlumbingOriginalJointFixedCoreNeckCover.lean`; `WentworthPlumbingOriginalJointGlobalChartedSpace.lean`; `WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions.lean`; `WentworthPlumbingOriginalJointOppositeCoreDisjoint.lean`; `WentworthPlumbingOriginalJointMixedCoreNeckCoordinates.lean`; `WentworthPlumbingOriginalJointMixedAnalyticFormulas.lean`; `WentworthPlumbingOriginalJointPlusCoreNeckAnalytic.lean`; `WentworthPlumbingOriginalJointMinusCoreNeckAnalytic.lean`; `WentworthPlumbingOriginalJointReciprocalPartial.lean`; `WentworthPlumbingOriginalJointMixedInverseAnalytic.lean`; `WentworthPlumbingOriginalJointGlobalIsManifold.lean`; `WentworthPlumbingOriginalJointProjectionHolomorphic.lean`; `WentworthPlumbingOriginalCentralMarkedNodeTopology.lean`.

The explicit complete per-file proof descriptions, original geometric input links, and certification boundaries are in [the permanent iteration log](WENTWORTH_ITERATION_GAP_LOG.md). All 18 source files were read back from the working GitHub branch; static declaration-line scan found zero literal `sorry`, `admit` or `axiom` declarations. **No compilation, kernel checking, axiom audit, CI/Actions, new branch or unrelated merge occurred.**

### CURRENT FIRST OPEN LEAF AFTER SIXTH BISECTION

**G1C-3D2 — actual central ANALYTIC NODAL EXTENSION `zw=t` across t=0.** The noncentral two-dimensional complex analytic total family over D* is SOURCE-CANDIDATE filled, and its compact-preimage point-set properness on D* is SOURCE-CANDIDATE. The separately constructed t=0 CENTRAL point quotient is SOURCE-CANDIDATE compact Hausdorff.

**STILL OPEN:** Construct ONE honest total complex-analytic/scheme space over the UNPUNCTURED disk with analytic local model `{(z,w,t): zw=t}`, glue its two branches to the unchanged ORIGINAL marked compact curves, show its t!=0 restriction matches the already source-built original noncentral open chart family, and identify its exact t=0 singular local ring `ℂ{z,w}/(zw)`, original normalization maps and marked node. Prove relative flatness/smoothness for t!=0, topological/analytic properness across t=0 and any stability/genus conditions actually required. A topological node obtained by Quot is NOT yet an analytic node and does not imply the required degeneration.

**G1C-3F — still OPEN independently:** show the old individually constructed fixed-t compact sewn complex surface topology and full analytic atlas agree with the fibre structures induced by the newly built noncentral t-total `ChartedSpace ℂ²`; continuous fibre inclusions alone are insufficient.

**Analytic descendants still OPEN:** G1C-4 physical original harmonic Dirichlet and full metric-specific normal/jump comparison; G2 original primed jump zeta determinant & normalized limit 1/2; G3 BFK/disk exact zeta gluing; G4 global true Fay/period/Arakelov & anomaly; G5 genuine Faltings/delta/genus-one anchor and unconditioned original bosonization coefficient.

**Next iteration should attack the real central `zw=t` analytic node/local ring and its original marked-chart gluing, not redo noncentral Fourier, quotient openness, or abstract source-only atlas assembly.** The entire status remains SOURCE-CANDIDATE pending Lean kernel elaboration, expressly forbidden for the present user workflow.


## LATEST checkpoint — seventh G1C bisection (2026-10-12): real zw=t local model, both OLD branch attachments and one unpunctured topology

**Source-level status only. No Lean/lake build, compilation, GitHub Actions, new branch, kernel checking or axiom audit.**

### What the previous first gap has actually yielded

**Starting branch HEAD:** `525b9e27a11cf97300f46903e99c6df0cd5f465f`. The previous source had a complete SOURCE-CANDIDATE noncentral original-family ℂ² atlas over D*, the real original compact marked central point quotient, and compact-preimage properness over D*, but the local model zw=t had NOT been attached to either true original geometric point carrier.

**Local analytic geometry SOURCE-CANDIDATE:** Define Ω with the SAME original marked b_plus,b_minus cutoffs:
```
Ω = {(z,w)∈ℂ² : |z|<exp(b_plus), |w|<exp(b_minus), |zw|<exp(2a0)}
t(z,w)=z*w.
Ω∩{t=0} = (Ω∩{z=0}) ∪ (Ω∩{w=0}),
(Ω∩{z=0})∩(Ω∩{w=0}) = {(0,0)}.
```
The total region Ω is genuinely OPEN in the complex two-dimensional coordinate plane, and t(z,w) is jointly analytic; the central fibre is singular AT THE ORIGIN, not the total two-dimensional analytic coordinate domain.

**Exact t≠0 comparison SOURCE-CANDIDATE:** The map `(z,w)↦(t=zw,z)` has a two-sided HOMEOMORPHISM from Ω with t!=0 to the ALREADY CONSTRUCTED old original `JointNeckCoordinate`, inverse `(t,z)↦(z,t/z)`, with strict original bounds checked. Composing with the already built REAL `jointNeckPoint` is an OPEN EMBEDDING onto exactly the old joint neck subset of the original noncentral sewn family, carrying the true same t and literal old complex coordinates. This is the required **comparison to original physical sewing**, not a detached local model.

**Exact t=0 comparison SOURCE-CANDIDATE:** The z-axis goes to `centralPlus(originalPlusChart.symm z)`, the w-axis to `centralMinus(originalMinusChart.symm w)`, with the SAME original marked projective curves. The inverse chart at zero is the old marked center. Both branch maps inject, and the source proves they intersect only when z=w=0, at the existing original central marked-point Quot node.

**Global underlying extended topology SOURCE-CANDIDATE:** `ExtendedPoints = oldRealNoncentralSewnTotal ⊕ oldCentralMarkedQuot`. Attach every local (z,w) to its old noncentral sewn point if zw!=0 or its old marked original curve branch if zw=0. The original parameter t=zw is preserved. The unpunctured total topology is the FINAL quotient topology generated simultaneously by the old genuine noncentral total topology, the old original central Quot topology and the analytic Ω complex topology, using their exact physical attachment maps. This is NOT the incorrect disjoint-fibre topology. Inclusion/attachment continuity and extended parameter continuity have source proofs.

**Noncollapse and central open neighborhood SOURCE-CANDIDATES:** The full Ω attachment is injective across all t because each central old marked branch injects and two axes intersect only at the same origin; t!=0 uses the exact old joint-neck injection. The marked-coordinate disk images of both full original old curves form a genuinely OPEN subset of the existing central Quot, proved via exact saturation on BOTH original curve preimages. Its union with the old genuine joint-neck open subset is the ENTIRE image of Ω in the extended total. Consequently this WHOLE IMAGE is OPEN in the new final total topology. Importantly this does NOT YET show openness of images of ARBITRARY smaller subsets U⊂Ω, so a topological embedding or continuous inverse at the new central node has NOT been formally obtained.

**Existing Mumford node algebra REUSED:** `RequestProject/Mumford/NodeCotangentDefect.lean` ALREADY contains `NodeRing R π = R[x,y]/(xy-π)`, the coordinate product relation and regular-sequence lemmas. New source specializes to `R=Polynomial ℂ, π=Polynomial.X` and reuses x*y=t and x/y regularity; the central model `NodeRing ℂ 0` obeys x*y=0. No second Wentworth nodal algebra or new generic deformation-ring theorem was invented. The analytic local ring of convergent power series `ℂ{z,w}/(zw)`, its structure-sheaf realization on the OLD original marked central family, and global relative flatness remain UNPROVED.

### Actual new committed files (10, under RequestProject/Archimedean)

`WentworthPlumbingOriginalCentralNodeAnalyticLocal.lean`,
`WentworthPlumbingOriginalCentralNodeNoncentralComparison.lean`,
`WentworthPlumbingOriginalCentralAxesMarkedAttachment.lean`,
`WentworthPlumbingOriginalCentralNoncentralOldFamily.lean`,
`WentworthPlumbingOriginalCentralExtendedCarrier.lean`,
`WentworthPlumbingOriginalCentralExtendedTopology.lean`,
`WentworthPlumbingOriginalCentralExtendedLocalInjective.lean`,
`WentworthPlumbingOriginalCentralMarkedNeighborhoodOpen.lean`,
`WentworthPlumbingOriginalCentralLocalImageOpen.lean`,
`WentworthPlumbingOriginalCentralNodeMumfordAlgebraBridge.lean`.

The permanent chronological log [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md) records the precise functionality and current first leaf. All ten new Lean source files were READ BACK from the EXISTING branch and had ZERO static declaration-line occurrences of `sorry`, `admit`, or `axiom`. This is **not Lean elaboration, kernel verification or a mathematical proof audit**; the source MAY contain elaboration errors.

### Revised ordered remaining mathematical gaps

1. **G1C-3E1 — FIRST MATHEMATICALLY OPEN LEAF:** Prove `centralLocalIntoExtended : Ω→ExtendedPoints` sends EVERY open U⊂Ω to an open subset of the final extended topology. Break into the genuine old noncentral Ω^× image, which must be open by the existing original noncentral homeomorphism/open-neck, the TWO original t=0 axis restrictions which must be open after original-marked-chart inverse map and central-node saturated Quot, and the local model preimage U guaranteed by injectivity. Then derive `IsOpenEmbedding`, local inverse continuity and a TRUE local analytic chart at the old original node. **Open overall image alone is insufficient.**
2. **G1C-3E2 — OPEN:** Glue the full original old plus/minus chosen holomorphic core charts and the central Ω chart across t=0 in one accepted complex-analytic total space/structure sheaf; prove the local central analytic node stalk is `ℂ{z,w}/(zw)` and its normalization is the two original marked-curve branches. Precisely relate the existing Mumford POLYNOMIAL node presentation to the analytic germ (cannot equate polynomial and convergent rings directly).
3. **G1C-3E3 — OPEN:** Establish actual properness of the extended holomorphic family across t=0 and relative flatness/semistable-node properties; the earlier compact-preimage theorem proves only the old PUNCTURED t-family.
4. **G1C-3F — OPEN:** Verify each old fixed-t quotient compact analytic curve is the topological and analytic fibre induced by the ONE new extended family.
5. **G1C-4 — OPEN:** Full global original harmonic Dirichlet solutions and metric-specific H¹ boundary trace/outward Neumann jump comparison with old two-cap sewn operator.
6. **G2 — OPEN:** actual physical primed jump zeta/Fredholm determinant and normalized limit 1/2.
7. **G3 — OPEN:** true BFK gluing/disk determinant, with zero-mode and length conventions.
8. **G4 — OPEN:** original Fay/period/prime-form/Arakelov metric and precise Polyakov–Alvarez anomaly.
9. **G5 — OPEN:** actual Faltings delta, genus-one anchor and unconditioned Wentworth bosonization constant.

**Next bisection: central t=0 original axis OPEN SUBSETS for arbitrary local U, then a genuine Ω open embedding, then global analytic local-ring/sheaf gluing.** Do not return to detached Fourier or local algebra that is already formalized in Mumford. The no-compilation instruction remains in force.


## LATEST — eighth G1C bisection checkpoint, 2026-10-12: original central node OPEN EMBEDDING; next old-core extension

**See permanent chronological source and gap log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md). Prior first gap "prove images of arbitrary Ω-open subsets open" is now SOURCE-CANDIDATE filled; the old note that an open TOTAL image is insufficient remains historically correct but is no longer the CURRENT first gap.

**Starting original branch head:** `d9cfa4355292d1f2425f70340000c48e0d9d60ff`. **Round source milestone:** `7ae1893a7d12295a7333bbdecc9230cd4707687e`, with further nine modules, currently the round's last source repair `fe7cb915c7bf07b1dca275a143906683105d6700`. All `.lean` source candidates remain **UNCOMPILED** and may contain elaboration errors; no Actions, CI, `lake`, axiom certification, branch creation or unrelated merges.

### First mathematical gap at round start — filled at source-candidate level

**Previous FIRST G1C-3E1:** the actual local model `centralLocalIntoExtended : Ω→ExtendedPoints`, with `t=zw`, was already source-proved continuous, injective, and had open WHOLE image. That was insufficient for an actual local complex chart.

**Now source-level derivation of open images for EVERY open U⊂Ω:**

1. Every U is the restriction of a true complex-coordinate OPEN W⊂Ω. Define its REAL original central axis slices `W_+={z|(z,0)∈W}` and `W_-={w|(0,w)∈W}`. Both are open, and their original marked inverse images are OPEN in the two SAME projective complex curve point spaces.
2. Prove the quotient saturation of these arbitrary axis slices at the ONLY cross-component real original central identification: both old marked centers belong to the respective slices precisely when the SAME complex coordinate origin (0,0) belongs to W. Hence their union is OPEN in the SAME old central compact marked-point Quot, not an arbitrary glued node.
3. Prove that union is EXACTLY the central t=0 part of the ACTUAL node-local attachment image for any W⊂Ω. This includes the negative branch at w=0, whose image is the same old marked Quot point as the positive branch.
4. The old t≠0 preimage of `centralLocalIntoExtended '' U` is exactly the image of the U-nonzero part through the earlier ORIGINAL `centralNoncentralIntoOld` OPEN EMBEDDING. The central preimage is the OPEN original Quot axis union in (1)-(3). The local Ω preimage is literally U by actual physical central attachment injectivity.
5. Use the original THREE raw summands' FINAL topology universal property. `centralLocalIntoExtended` maps ARBITRARY U-open local subsets to OPEN subsets in the extended total family. Previous continuity/injection and this new `IsOpenMap` produce a genuine **SOURCE-CANDIDATE `IsOpenEmbedding`** into the real ORIGINAL unpunctured total-family topology.
6. Obtain an actual `OpenPartialHomeomorph ExtendedPoints (ℂ×ℂ)` with SOURCE exactly the old physical local attachment image and TARGET exactly Ω, true coordinate evaluation (z,w), old central marked-node coordinate (0,0), and original extended projection `π(z,w)=zw` jointly COMPLEX ANALYTIC on its entire open target, including t=0.

This resolves the previous first local TOPOLOGICAL theorem at source level without inventing a free `IsOpenEmbedding` hypothesis or a detached analytic node.

### Additional genuine original-geometry progress

**Original full-disk fixed-core point maps and global COVER.** Construct the unpunctured original complex disk `D={t:|t|<exp(2a0)}` and the two products `D×(old C_plus minus initial marked closed disk R0)` and `D×(old C_minus minus R0)`. Their actual point maps go to the SAME old sewn quotient for nonzero t and to the SAME previously built original compact central marked-point Quot at t=0. Complex parameter t is preserved literally. Every extended-family point is covered by those two original full-disk core images plus the newly constructed Ω local analytic-node image: noncentral coverage reuses the old genuine three-way theorem; the old full-curve t=0 points outside the fixed exterior lie in the initial closed marked disk, hence in the TRUE larger marked-node Ω disk.

**The whole OLD noncentral family embeds openly.** For any open U of the actual old t!=0 total space, its original extended image has preimage U in the old raw summand, empty preimage in the central Quot, and an open preimage in the true local Ω of noncentral points, by the earlier genuine original `(z,w)↔(zw,z)` homeomorphism and old original open sewn neck. Therefore literal `oldIntoExtended` is an actual SOURCE-CANDIDATE OPEN EMBEDDING, stronger than the earlier continuous inclusion.

**Reusing ALL original noncentral analytic charts.** Since old sewn total embeds openly, lift its PREVIOUS genuine `ChartedSpace (ℂ×ℂ)` chosen core/neck partial homeomorphisms unchanged through `lift_openEmbedding`. Every old source-containing chart retains its old real original coordinate value; the transition of any two is EXACTLY the old complex analytic transition on the complete overlap, by Mathlib's `lift_openEmbedding_trans`. This prevents redoing any fixed-t Fourier or old two-variable core atlas.

**The true central-to-OLD joint neck analytic overlap.** The new node `OpenPartialHomeomorph` and the lifted old JOINT sewn neck chart overlap exactly along actual original nonzero sewn neck points. The proof extracts the SAME original local (z,w) and sewn joint neck (t,z) from arbitrary overlap source points. The actual chart transition from node to old neck is `(z,w)↦(zw,z)`; its reverse is `(t,z)↦(z,t/z)`, with real original z!=0 proved from the old neck source. Both functions are jointly complex analytic on their TRUE partial-homeomorphism transition sources, not merely as isolated abstract scalar formulas.

**New committed files (9), all `RequestProject/Archimedean/`:**

`WentworthPlumbingOriginalCentralArbitraryAxisSlicesOpen.lean`,
`WentworthPlumbingOriginalCentralZeroAxisImageEquality.lean`,
`WentworthPlumbingOriginalCentralArbitraryLocalOpenEmbedding.lean`,
`WentworthPlumbingOriginalCentralNodeOpenChart.lean`,
`WentworthPlumbingOriginalCentralExtendedFixedCoreSource.lean`,
`WentworthPlumbingOriginalCentralExtendedCoreNodeCover.lean`,
`WentworthPlumbingOriginalCentralOldFamilyOpenEmbedding.lean`,
`WentworthPlumbingOriginalCentralOldAtlasLift.lean`,
`WentworthPlumbingOriginalCentralOldNeckAnalyticOverlap.lean`.

All nine new files were READ BACK from GitHub on the SAME existing branch, totaling 80,610 source characters; static scan found NO literal declaration lines beginning `sorry`, `admit` or `axiom`. Several small source repairs corrected original central Quot witness equality orientations and full local chart source/target calculation. **This is only static file presence and candidate source review, NOT Lean elaboration or kernel certification.**

### UPDATED ordered mathematical gap list — NEXT iteration must use this list

1. **G1C-3E2b — FIRST STILL MATHEMATICALLY OPEN:** REAL original fixed positive/negative projective complex-fibre exterior maps `extendedPlusCoreIntoTotal`, `extendedMinusCoreIntoTotal` from the FULL unpunctured complex parameter disk D must be shown OPEN EMBEDDINGS in the current extended final topology. The current source constructs both maps with exact old/central restrictions and proves their images plus Ω cover the entire family, but has NOT proved their CONTINUITY, OPENNESS of arbitrary core-open images, injection across t, or analytic ℂ² charts over central core points.
   - Bisection: for any old-core open U⊂D×oldExterior, check its preimage under old noncentral sewing map is OPEN via old fixed-core open embedding; under central marked Quot is the unchanged original exterior slice (no physical marked-node identifications); under the local new Ω is the TRUE marked chart inverse-coordinate criterion involving `t=zw`, so open by jointly analytic original chart coordinate maps.
   - From both open embeddings, lift the SAME original chosen core chart times identity in t into the FULL extended family, prove the old central source points are really chart-covered, and prove the mixed new-node ↔ old-relative chosen-core transitions analytically in two variables. Do NOT import a detached full-family atlas as an assumption.
2. **G1C-3E2c — OPEN:** assemble ONE complete complex analytic atlas/structure sheaf on the actual unpunctured family; identify singular central analytic local ring with convergent `ℂ{z,w}/(zw)` and prove original normalization branches. Existing `ArithCoh.Mumford.NodeRing` is a POLYNOMIAL model; polynomial quotient does NOT by itself establish convergent analytic germ.
3. **G1C-3E3 — OPEN:** prove global properness across zero, relative flatness and semistable degeneration/stability hypotheses for the REAL original family. Prior topological compact-preimage properness is only over D*, although its new Ω neighborhood has correct local analytic multiplication parameter.
4. **G1C-3F — OPEN:** show the prior old fixed-t compact sewn analytic curve is precisely the fibrewise topology and induced complex-analytic structure of the new full extended family.
5. **G1C-4 — OPEN:** actual original metric-dependent harmonic Dirichlet solution, matched H¹ boundary traces and physical outward Neumann jump identification with full Arakelov/conformal factors.
6. **G2 — OPEN:** real primed jump spectral/relative-zeta determinant and normalized shrinking-neck limit 1/2.
7. **G3 — OPEN:** original global BFK plus disk spectral determinant, zero-mode and exact boundary-length conventions.
8. **G4 — OPEN:** genuine A-normalized Fay/period/prime form/Arakelov and Polyakov–Alvarez anomaly data on the SAME extended original family.
9. **G5 — OPEN:** genuine Faltings/delta degeneration, genus-one normalization and unconditional Wentworth bosonization coefficient.

**CERTIFICATION LIMIT:** all "filled" statuses above mean SOURCE-CANDIDATE mathematical theorem declarations, not typechecked Lean. Compilation remains expressly disabled by the user. At no point does an absence of `sorry` prove the declarations elaborate or validate imported assumptions.

**Next exact first leaf:** ORIGINAL FULL-DISK fixed-core REAL open embeddings across t=0, followed by actual new-node↔extended-old-core holomorphic compatibility. Do not re-prove the original local Ω open embedding, original noncentral relative atlas or detached Fourier calculations.


## LATEST — ninth G1C bisection checkpoint (2026-10-12): TOPOLOGY REPAIR and two genuine full-disk original core charts

**Permanent iteration-by-iteration log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md), ninth G1C entry. Previous "first open gap = original full-disk fixed-core open embeddings" is now SOURCE-LEVEL ADDRESSED **but ONLY after replacing the defective legacy central extension topology**. This register retains earlier logs as historical evidence; their topology-specific conclusions cannot be silently transported into the new corrected model.

**Branch:** `codex/wentworth-branch`. **Starting head:** `3153818c2c1a6e4ad3da5d639b75f0bb18032106`. **Latest source-before-doc head:** `3f37f799a9ba653ed6275d2a1829245c7da76a2c`. No Lean compilation, CI, new branch or axiom audit; all mathematical statements are uncompiled source candidates, not kernel verification.

### Structural obstruction found by actual source review

The old `ExtendedPoints = OldTotalPoints ⊕ CentralPoints` carrier was topologized by the final topology of only three inputs: old D* sewn family; original central two-curve marked Quot; and the local complex node Ω with `t=zw`. It did NOT include the two unpunctured products of the original projective compact curve fixed exteriors. Therefore continuity of ordinary fixed original compact-curve points through t=0 OUTSIDE the node chart could not be justified.

The new `WentworthPlumbingOriginalCentralLegacyTopologyObstruction.lean` proves the precise legacy artifact: for any original central Quot-open U disjoint from the marked node Ω-neighborhood, its CENTRAL-ONLY image is open in the old extended topology. Its preimage in an original whole-disk plus/minus fixed exterior product is EXACTLY `{(t,p):t=0, centralPlus/Minus(p)∈U}`, with no nonzero-t points. This exposes the omitted relative-t gluing condition; nonemptiness of such U meeting an original exterior is conditional on original marked chart geometry and is not invented. A global smoothing cannot rely on old `IsOpenEmbedding` theorems about that three-source model.

### Corrected underlying topology and geometric source tests

The new `P.extendedTotalTopologyWithCores` retains the EXACT same real original point carrier and same physical sewing, but is the coinduced final topology of FIVE actual original source maps:
```
old REAL noncentral sewn D* family
⊔ original REAL two-full-curve central marked Quot
⊔ original analytic Ω⊂ℂ², with t=z*w
⊔ D×(original positive compact curve outside initial marked closed disk R0)
⊔ D×(original negative compact curve outside initial marked closed disk R0)
      ↓ all five original geometric maps (now continuous)
same ExtendedPoints real point carrier, with original extended t projection continuous
```
This topology is generally COARSER than the old three-source one, since two additional original open-preimage tests are imposed. The source proves the same `extendedParameter` continuous and all FIVE actual inclusions continuous; both original whole-disk curve points now have genuine t-variation even away from Ω.

**Critical path bisection completed (SOURCE CANDIDATES):**
- BOTH full-disk original fixed exterior point maps are injective: t equality first, then old noncentral fixed-core original seam no-collapse or central original full-curve Quot injectivity.
- Any original full-core OPEN U has an OPEN image preimage on the OLD noncentral sewn family: old actual fixed-core `IsOpenEmbedding` + continuous literal D*→D restriction.
- At the old central Quot, the two original marked centers are in the INITIAL closed marked disks and NOT fixed exteriors; hence every old fixed-exterior open slice has an OPEN central image. Exact two-curve Quot preimages: same original curve slice, opposite curve EMPTY.
- The real local node Ω contains the TRUE positive/negative core overlap only at `|z|>R0` or `|w|>R0`. Explicit ORIGINAL old marked inverse-coordinate maps `(z,w)↦(t=zw,oldPlusChart.symm z)` and `(z,w)↦(t=zw,oldMinusChart.symm w)` are jointly continuous. Both are physically the SAME real extended point as their original full-core image, for t=0 and t≠0; conversely, equality of original sewn points FORCES that radius bound and exact coordinate. Thus arbitrary full-core OPEN U pulls back to OPEN Ω subsets using these WHOLE-overlap iff theorems.
- The two original full-disk fixed exteriors NEVER intersect: physical old D* positive/negative exteriors disjoint; old central Quot only equates the two original marked centers which are excluded from both fixed exteriors. The own-source preimage of each arbitrary U is U (injectivity), and opposite-core preimage is EMPTY.
- Combining ALL FIVE original open preimage tests in the corrected coinduced topology proves original full-disk `extendedPlusCore_isOpenEmbedding_repaired` and `extendedMinusCore_isOpenEmbedding_repaired`. These are NEW topological theorem declarations, not recycled legacy `IsOpenEmbedding` lemmas.
- Old original chosen projective complex-curve charts then lift independently to repaired full-disk ℂ² partial homeomorphisms at BOTH sides' original compact-curve exterior points, including at t=0, with literal original coordinates `(t,oldChosenChart(p))` and real source coverage of each anchor.

**Files created — 15 new actual modules under `RequestProject/Archimedean/`:**

`WentworthPlumbingOriginalCentralTopologyWithCores.lean`,
`WentworthPlumbingOriginalCentralExtendedCoreNoCollapse.lean`,
`WentworthPlumbingOriginalCentralFixedExteriorQuotOpens.lean`,
`WentworthPlumbingOriginalCentralExtendedCoreOldOpenSlices.lean`,
`WentworthPlumbingOriginalCentralNodeFullCoreOverlapCoordinates.lean`,
`WentworthPlumbingOriginalCentralLegacyTopologyObstruction.lean`,
`WentworthPlumbingOriginalCentralNodePlusCoreSamePoint.lean`,
`WentworthPlumbingOriginalCentralNodePlusCoreOverlapIff.lean`,
`WentworthPlumbingOriginalCentralExtendedPlusCoreNodeAndQuotOpens.lean`,
`WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding.lean`,
`WentworthPlumbingOriginalCentralNodeMinusCoreSamePoint.lean`,
`WentworthPlumbingOriginalCentralNodeMinusCoreOverlapIff.lean`,
`WentworthPlumbingOriginalCentralExtendedMinusCoreNodeAndQuotOpens.lean`,
`WentworthPlumbingOriginalCentralExtendedMinusCoreOpenEmbedding.lean`,
`WentworthPlumbingOriginalCentralExtendedCoreChartsRepaired.lean`.

All fifteen new files were READ BACK from current GitHub branch. A static scan found ZERO literal declaration lines beginning `sorry`, `admit` or `axiom` in them. The text is **NOT typechecked or kernel verified**, and old imported source itself remains uncertified. A small new source correction fixes the old marked center exterior exclusion's double-negation proof. CI/Actions/new branches remained unused.

### UPDATED ordered remaining gaps (ninth checkpoint; authoritative for next iteration)

1. **G1C-3E1-REPAIRED — FIRST STILL MATHEMATICALLY OPEN:** The OLD `centralLocalIntoExtended_isOpenEmbedding` and `centralExtendedNodeOpenChart` were derived in the SUPERSEDED three-source topology and must NOT be used as a node chart on `extendedTotalTopologyWithCores`. For ANY Ω-open U, the old/central/local openness checks remain valid on their own source topologies. **NEW missing checks:** the image `centralLocalIntoExtended '' U` must pull back to OPEN subsets of BOTH ORIGINAL whole-disk fixed-core sources. Since actual node↔core overlap is EXACTLY `Ω_plus={|z|>R0}` and `Ω_minus={|w|>R0}`, prove the true original coordinate maps from these opens to the full-core products are **open embeddings**, with inverse `(t,p)↦(z=originalPlusMarkedChart(p),w=t/z)` and `(t,q)↦(z=t/w,w=originalMinusMarkedChart(q))`. Then recover real repaired `IsOpenEmbedding` for node Ω, its genuine `OpenPartialHomeomorph` and holomorphic local t=zw.
2. **G1C-3E2a-REPAIRED:** The OLD `oldIntoExtended_isOpenEmbedding` and old atlas lift are also LEGACY three-source topology lemmas. For an arbitrary old noncentral open U, prove its pullbacks along BOTH newly added original full-disk core maps are OPEN, then re-lift old relative chosen core/neck charts in the REPAIRED topology. The old source-level nine-case noncentral analytic atlas is unchanged as an old-fibre result but not yet transported.
3. **G1C-3E2c:** Assemble one complete relative ℂ² `ChartedSpace` from genuine repaired node and BOTH new repaired old-core chosen charts. Prove the source-wide original node↔old chosen holomorphic overlap for both signs, including at t=0. Derive `IsManifold` and jointly holomorphic extended original parameter `π` from the one REPAIRED atlas.
4. **G1C-3D analytic local ring and normalization:** Existing Mumford algebraic `ℂ[t,x,y]/(xy−t)` and t=0 `ℂ[x,y]/(xy)` remain algebraic presentation input, not a proof of the real original analytic stalk `ℂ{z,w}/(zw)` or original normalized branches' analytic isomorphism.
5. **G1C-3E3:** Prove original full repaired-family Hausdorffness, topological/analytic properness on compact neighborhoods of 0 and relative flatness of the genuine t=zw smoothing; do not promote compact individual fibres or D* properness to central properness.
6. **G1C-3F:** Prove old fixed-t sewn compact curve topology/analytic atlas equals the induced fibre from the single corrected complex-analytic extended family.
7. **G1C-4:** Physical original two-curve global harmonic Dirichlet source, H¹ boundary normal trace/domain, metric-correct original sewn Neumann jump.
8. **G2:** Genuine original primed jump spectral determinant, trace ideal/zeta normalization, limiting 1/2.
9. **G3:** Original BFK real disk determinant and physical lengths/zero-mode factors.
10. **G4:** Original global Fay/period/prime-form/Arakelov and Polyakov–Alvarez anomaly.
11. **G5:** Actual Faltings delta, genus-one reference and unconditioned bosonization coefficient.

**Bisection diagnosis:** The honest next leaf is NOT yet a new global theorem stating proper holomorphic smoothing. It is the genuine original annulus-to-fixed-core **OPEN MAP** on the true two-variable coordinates, followed by re-derivation of the node open chart IN THE CORRECTED TOPOLOGY. No compilation remains an explicit user instruction; source-candidate statuses cannot be called Lean certification.


## LATEST — tenth G1C bisection checkpoint (2026-10-12): FULL corrected original t=0 analytic atlas; first frontier global properness

**Chronological source audit and per-iteration gap list:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md), tenth G1C entry. All previous conclusions referring to the LEGACY three-source `extendedTotalTopology` remain HISTORICAL and cannot be substituted into the corrected family. This tenth iteration uses ONLY the repaired five-source `extendedTotalTopologyWithCores` for global node, old noncentral, and both old full-disk curve-core charts.

**Existing original branch:** `codex/wentworth-branch`. **Starting HEAD:** `bd3626a7a5a1eba5c4a73d0d61e85e2e620539cc`. **Source milestone HEAD before permanent-log commits:** `c91c9b7dca7541725613ed67dbcddce65fb03409`. No new branch, CI/Actions, Lean/lake compilation, or axiom audit. All statements below are UNCOMPILED Lean SOURCE CANDIDATES, not elaborated kernel theorems.

### Actual two-sided source bisection completed

**A. NODE versus FULL original projective curve products at t=0.** Prior mathematics constructed node-to-plus/minus coordinate maps on open original annuli `Ω_plus={|z|>exp(a0)}`, `Ω_minus={|w|>exp(a0)}`, and proved they represent the SAME actual original sewn extended-family points for all t, including the marked central original full-curve quotient. But continuous original node→core maps alone did NOT imply images of arbitrary node-open sets are open in the two ORIGINAL full-disk core sources.

This round proves the EXACT original old-core image domains independently:
```
plus overlap image:
  old p∈originalPlusMarkedChart.source,
  |originalPlusMarkedChart(p)|<exp(b_plus),
  |t|<|originalPlusMarkedChart(p)| exp(b_minus).

minus overlap image:
  old q∈originalMinusMarkedChart.source,
  |originalMinusMarkedChart(q)|<exp(b_minus),
  |t|<|originalMinusMarkedChart(q)| exp(b_plus).
```
These are OPEN subsets of the real products of the FULL complex parameter disk and the unchanged old compact projective original curve open exteriors. Openness is obtained by the original marked chart's `ContinuousOn` on its REAL open source, not by treating that partial chart as continuous outside its domain. The old fixed exterior excludes |z|≤R0 or |w|≤R0, so both denominators remain nonzero. Source-defined genuine inverse coordinate maps
`(t,p)↦(oldPlusMarkedChart(p),t/oldPlusMarkedChart(p))` and
`(t,q)↦(t/oldMinusMarkedChart(q),oldMinusMarkedChart(q))`
are JOINTLY continuous, including at t=0. They inverse the real old node annular coordinate maps in BOTH directions by the old marked chart inverse laws and exact complex division identity. Therefore BOTH original annular maps are homeomorphisms onto these REAL OPEN original full-core image subsets, and have `IsOpenEmbedding` SOURCE-CANDIDATE proofs.

**B. GENUINE corrected node local chart.** For an arbitrary open U⊂Ω, its image in the actual original five-source corrected family has open preimages in ALL five geometric gluing inputs:
- old original D* sewn family: actual old joint-neck open embedding on U∩{zw≠0};
- old central marked Quot: the real original marked-axis open slice image of U, previously proved saturated at the two original marked centers;
- node Ω itself: exactly U by original actual attachment injection;
- full positive original projective compact curve exterior product: OPEN annular image of U∩Ω_plus under the TRUE positive homeomorphism above;
- full negative original projective curve exterior product: OPEN annular image of U∩Ω_minus under the TRUE negative homeomorphism.
The corrected five-source final topology therefore yields an actual SOURCE-CANDIDATE `centralLocalIntoExtended_isOpenEmbedding_repaired`, not a transfer from the prior three-source theorem. It produces the genuine NEW repaired `centralExtendedNodeOpenChart_repaired : OpenPartialHomeomorph ExtendedPoints (ℂ×ℂ)` with exact old original central node at (0,0) and exact complex parameter t=zw on the WHOLE chart target, jointly complex analytic.

**C. GENUINE corrected old noncentral D* family.** For any old noncentral-family open U, its preimage in each new full-disk original positive/negative core product is EXACTLY the OPEN nonzero-t restriction of the unchanged old fixed-core inverse image of U. The two relative core→old restrictions are jointly continuous; their source domain {t≠0} is truly open in the full complex disk. These TWO new preimage checks, together with the three old ones, produce `oldIntoExtended_isOpenEmbedding_repaired`. Only now may the original old noncentral relative analytic chosen atlas and both original joint-neck ↔ central node transition maps be lifted into the CORRECTED unpunctured family topology. The whole old-to-old relative analytic atlas and both old-neck/zw-node holomorphic comparisons are SOURCE-CANDIDATE revalidated.

**D. ORIGINAL full corrected global analytic ChartedSpace and complex manifold.** The real old original plus/minus full-disk fixed exterior open embeddings were independently completed in the previous ninth round and their chosen old complex-curve charts lifted into the CORRECTED topology. This tenth round inherits same-sign analytic chosen-to-chosen chart transitions from the OLD original smooth projective complex curve atlas times identity t; opposite-sign fixed-core chart overlap is EMPTY under the true old physical noncollapse; node self transition is identity.

For the FOUR mixed REAL original node↔chosen-core directions, the source explicitly extracts an ACTUAL old curve point and node coordinate on EVERY full relative partial-homeomorphism transition source, using the earlier necessary-and-sufficient ORIGINAL old quotient overlap `|z|>R0` or `|w|>R0`. It then proves the ACTUAL chosen-core→node transitions are:
```
(t,u) -> (F_plus(u), t/F_plus(u)),
(t,u) -> (t/F_minus(u), F_minus(u)),
```
where F_± are the pre-existing holomorphic old chosen-to-marked partial charts and the denominator nonzero is derived from old real original exterior geometry.

Reverse analytic comparison is not asserted from mere homeomorphism continuity. For an arbitrary REAL open partial homeomorphism T with the complete original source/value equality, the true inverse laws produce the ACTUAL inverse formulas:
```
(z,w) -> (z*w, F_plus.symm(z)),
(z,w) -> (z*w, F_minus.symm(w)).
```
The original F_±.symm are ALREADY proved holomorphic in the old compact projective complex curve source; multiplication zw is jointly complex analytic. Hence both reverse transitions are analytically regular on the ENTIRE actual source, including t=0.

A source-selected globally covering `originalExtendedChartedSpace_repaired` is built from EXACTLY the three physical relative chart families. All NINE ordered chart-pair cases then produce `originalExtendedRelativeChartFamily_analytic_repaired` and an uncompiled `IsManifold (modelWithCornersSelf ℂ (ℂ×ℂ)) ω P.ExtendedPoints` for the FULL corrected original unpunctured total-space point carrier. Crucially, this is NOT merely a relative family of separately smooth fixed-t compact curves: it is one source-level ℂ² analytic atlas simultaneously including t=0 and the true old node.

**E. Original relative parameter holomorphic on the entire corrected family.** In both full-disk old original chosen-core relative charts, the ACTUAL family projection is the FIRST complex coordinate t, proved from literal open embedding/product-chart inverse laws. In the new corrected central node chart it is the COMPLEX PRODUCT `z*w`. The source classifies every selected global chart by one of these three types and proves `AnalyticOnNhd ℂ` of the actual original extended parameter in EVERY chosen chart. This does not yet certify flatness, properness or the existence of a sheaf of convergent analytic functions in Lean.

**F. Separate first properness prerequisites.** Original central fibre:
```
{y:ExtendedPoints | extendedParameter(y)=0}
     = range(centralIntoExtended)
```
literally equals the previous actual two-FULL-old-projective-curve marked-node quotient. That original central Quot was independently proved compact from the two old compact projective complex curve point topologies. The corrected central inclusion is continuous, so the full t=0 fibre is COMPACT. Because the same corrected extended complex parameter is continuous and {0} closed in ℂ, that fibre is also CLOSED in the corrected total space. The family is also surjective onto every allowed original full-disk parameter: actual old physical sewn points for t!=0, the original marked node for zero.

This is NOT global properness: compact preimages over parameter sets approaching t=0 and the total-space Hausdorff axiom remain unproved.

### EXACT NEW source files (17, all RequestProject/Archimedean)

1. `WentworthPlumbingOriginalCentralNodePlusCoreOverlapHomeomorph.lean`
2. `WentworthPlumbingOriginalCentralNodeMinusCoreOverlapHomeomorph.lean`
3. `WentworthPlumbingOriginalCentralNodeOpenEmbeddingRepaired.lean`
4. `WentworthPlumbingOriginalCentralNodeOpenChartRepaired.lean`
5. `WentworthPlumbingOriginalCentralOldFamilyCoreTestsRepaired.lean`
6. `WentworthPlumbingOriginalCentralOldFamilyOpenEmbeddingRepaired.lean`
7. `WentworthPlumbingOriginalCentralOldAtlasLiftRepaired.lean`
8. `WentworthPlumbingOriginalCentralOldNeckAnalyticOverlapRepaired.lean`
9. `WentworthPlumbingOriginalCentralFullCoreSameSideAnalyticRepaired.lean`
10. `WentworthPlumbingOriginalCentralFullCoreOppositeAnalyticRepaired.lean`
11. `WentworthPlumbingOriginalCentralExtendedGlobalChartedSpaceRepaired.lean`
12. `WentworthPlumbingOriginalCentralFullCoreNodeTransitionWitnessesRepaired.lean`
13. `WentworthPlumbingOriginalCentralFullCoreToNodeAnalyticRepaired.lean`
14. `WentworthPlumbingOriginalCentralNodeToFullCoreAnalyticRepaired.lean`
15. `WentworthPlumbingOriginalCentralExtendedGlobalIsManifoldRepaired.lean`
16. `WentworthPlumbingOriginalCentralExtendedProjectionHolomorphicRepaired.lean`
17. `WentworthPlumbingOriginalCentralCompactClosedFibreRepaired.lean`

All 17 files were read back from the SAME GitHub branch; no literal declaration lines beginning `sorry`, `admit` or `axiom` were detected in new source. This is ONLY source availability and a static proof-hole scan, not Lean elaboration or axiom analysis. The user expressly prohibited compilation.

### Ordered remaining mathematical gaps — UPDATED for next iteration

1. **G1C-3E3a — FIRST OPEN: global Hausdorffness + compact-preimage properness across zero.** The corrected full original t-family has source-level analytic ℂ² charts and holomorphic projection; its ENTIRE old central t=0 fibre is CLOSED and COMPACT. Old nonzero parameter compact-preimage properness was sourced in a previous round. **This does not imply global properness across zero.** Construct a ONE-FULL-DISK original moving-cut raw carrier over all t (uncut original full projective curves at 0, physical balanced cuts for t≠0) as a CLOSED subset of fixed `D×(C_plus⊔C_minus)`, deduce raw compactness over arbitrary compact D-parameter sets, and prove the actual raw-to-extended sewn map CONTINUOUS across zero in the genuine corrected node/core topology (not merely separately at each t). This continuous surjective proper-source comparison would give actual compact preimages. In parallel prove TOTAL T2/Hausdorffness, not merely Hausdorff individual fibres.
2. **G1C-3D3 — OPEN: actual analytic central node local ring / normalization.** The node is locally modeled by an honest open two-dimensional complex Ω with t=zw, but the formal analytic local-ring identification with CONVERGENT `ℂ{z,w}/(zw)` and analytic normalization into the TWO unchanged original marked projective compact curves has NOT been formalized. Existing `ArithCoh.Mumford.NodeRing` gives POLYNOMIAL quotient xy−t / xy, not the analytic germ or its sheaf.
3. **G1C-3E3b — OPEN: relative flatness and actual semistability.** Prove the actual original relative holomorphic projection is flat near t=0 using its true ℂ-analytic structure sheaf and genuine local model zw=t; show relative regularity off the central node and exact ordinary-double-point central fibre, plus any stability/genus hypotheses.
4. **G1C-3F — OPEN: old fixed-t total-fibre comparison.** Prove the original separately built compact sewn fixed-t quotient complex analytic atlas/topology equals the induced analytic fibre of the new corrected full total family, not just that inclusions are separately continuous or both constructions have similar charts.
5. **G1C-4 — OPEN: physically original metric-dependent global harmonic Dirichlet and Neumann jump.** Identify the physical two-cap boundary harmonic extensions, H¹ trace/normal, signed outward jump, exact metric/conformal/Arakelov factors and zero-mode sector on these ACTUAL globally sewn original curves.
6. **G2 — OPEN:** real original primed jump spectral determinant, trace ideal/zeta, and shrinking normalized limit factor 1/2.
7. **G3 — OPEN:** original BFK plus shrinking disk determinant, physical boundary length and zero-mode constants.
8. **G4 — OPEN:** original A-normalized Fay/period/prime-form/Arakelov metrics and Polyakov–Alvarez anomaly for the SAME relative geometry.
9. **G5 — OPEN:** global Faltings delta degeneration, genus-one normalization and unconditioned original Wentworth bosonization constant.

**Next mathematical bisection is NOT another ℂ² atlas.** Prioritize a genuine closed globally compact RAW ORIGINAL fixed-curve family across t=0, prove its continuity through the repaired five-source total topology, derive properness and Hausdorffness, and then prove the actual analytic node ring/flatness. Do not repeat old local Fourier or the already imported Mumford polynomial node algebra.

**CERTIFICATION:** Every claim labelled "source-candidate filled" remains UNCOMPILED Lean source, NOT kernel-verified, and may have elaboration or imported dependency errors. No CI or Actions were run.


## LATEST — eleventh G1C bisection checkpoint (2026-10-12): compact full raw t-family and shrinking-seam reciprocal continuity

**Permanent chronological gap log:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md), eleventh G1C iteration. **Existing branch:** `codex/wentworth-branch`; starting head `63df47ef2b6f64066088d4ca4bea180c3c908f46`; latest source head before log updates `b6a1d4a8dd8bf996b12984b65396f94867784108`. NINE new actual original source modules; no new branch, compilation, lake, Actions/CI or axiom audit. Every result remains an UNCOMPILED LEAN SOURCE CANDIDATE (possible elaboration/import errors), not kernel certification.

### New original geometric results and precise dependency bisection

**1. Global FULL-DISK raw compact source — SOURCE-CANDIDATE FILLED.** The earlier original noncentral moving cut lived as a closed subset of `D* × (OriginalPlusCurve ⊕ OriginalMinusCurve)`, yielding compact sewn preimages only for compact subsets of D*. The new true original raw carrier lives in ONE fixed `D × (OriginalPlusCurve ⊕ OriginalMinusCurve)` over the full complex disk. At arbitrary t, delete exactly the TRUE old marked chart points satisfying `||originalMarkedChart(p)|| < sqrt(||t||)`. The old general moving-deleted openness proof applies even at 0, because sqrt(norm t) is jointly continuous and the old marked charts are continuous on their true open source. The complement `fullAllowedFixed` is therefore CLOSED. At t=0, no original curve point is deleted: the raw central fibre contains BOTH ENTIRE old projective compact curves. At every nonzero t, the allowed subset is EXACTLY the old `fibreData(t).plus/minus.cutSet`, including the moving seam. The actual full raw subtype has a CLOSED EMBEDDING in this fixed compact-curve product. Thus `fullRaw_compact_over D` holds as source candidate for EVERY compact D in the FULL parameter disk, INCLUDING D containing 0 or accumulating at 0. This is global RAW compactness, not yet sewn properness.

**2. ONE actual original physical RAW→SEWN quotient — SOURCE-CANDIDATE SET-THEORETIC FILLED.** Construct `fullRawSewing : FullRawPoints → ExtendedPoints` using the exact previous physical `CutGlued` quotient at nonzero t, and the exact original primitive two-full-curve central marked Quot at t=0. It retains the identical original curve point and complex t. The new full raw map is parameter-preserving, agrees literally with `oldIntoExtended ∘ totalSewingProjection` on noncentral raw points, agrees with `centralPlus`/`centralMinus` on the two uncut central curve points, and is SURJECTIVE onto the SAME corrected five-source extended sewn carrier. No new abstract compact family or properness axiom is provided.

**3. Split continuity at NONZERO and ZERO strata — SOURCE-CANDIDATE FILLED SEPARATELY.** The old `TotalPreglued` moving-cut space is genuinely HOMEOMORPHIC to the OPEN nonzero stratum of the full raw family: both directions preserve the old original marked curves, exact parameter and physical cut witnesses, and are continuous in the fixed original ambient product. The full raw sewing map is therefore CONTINUOUS on this open nonzero stratum by the old original physical quotient continuity and corrected old family open inclusion. The closed central raw zero stratum is separately HOMEOMORPHIC to the disjoint sum of both FULL original projective compact curves and the raw sewing restriction there is exactly the continuous primitive marked Quot followed by corrected central inclusion, hence separately continuous. **These two statements do NOT imply continuity across t=0**, because the central stratum is CLOSED and the nonzero stratum OPEN, and shrinking nonzero seam points must converge correctly to the old marked node.

**4. Mathematical shrinking-seam reciprocal — SOURCE-CANDIDATE UNIFORM LIMIT FILLED.** On the TRUE physically retained original plus/minus marked cut,
```
sqrt(||t||) ≤ ||z|| (or ||w||)  ⇒  ||t|| ≤ ||z||² (or ||w||²).
```
For nonzero marked z/w the actual complex reciprocal satisfies the UNIFORM physical estimate `||t/z|| ≤ ||z||`, `||t/w|| ≤ ||w||`; if the marked coordinate is zero the original cut condition forces t=0. Define real physical wedge `W={(t,z):||t||≤||z||²}` and extend `R(t,z)=t/z` for z!=0, `R(t,0)=0`. The true original node graph equation `z*R(t,z)=t` holds everywhere on W, and `||R(t,z)||≤||z||`. The source proves filter-level `ContinuousWithinAt R W (0,0)` by sandwich/norm convergence; at any z!=0 ordinary complex division is continuous on an open neighborhood. Combining those yields `ContinuousOn R W` over the ENTIRE true original retained wedge. This is the genuine uniform singular-node analytic obstacle, not a fixed-t or scalar Fourier-model workaround.

**5. EXACT conditional properness endpoint — ONLY ONE SPECIFIC PREMISE OPEN.** For any D⊂FullParameter, raw sewing parameter preservation and surjectivity prove
```
{y:ExtendedPoints | extendedParameter(y)∈val(D)}
    = fullRawSewing '' {x:FullRawPoints | x.val.1∈D}.
```
The original raw domain on the right is already compact for compact D. Therefore `fullProjection_compactPreimage_of_continuousRaw` yields COMPACT sewn inverse images for arbitrary compact full complex parameter sets including t=0 **conditional on `Continuous P.fullRawSewing` in the actual corrected five-source topology**. This premise is exactly the still-open real gluing theorem, and no unconditional properness or Hausdorffness claim is made.

### Nine new source modules (all RequestProject/Archimedean)

`WentworthPlumbingOriginalFullDiskRawClosedCompact.lean`;
`WentworthPlumbingOriginalFullDiskRawFibreComparison.lean`;
`WentworthPlumbingOriginalFullDiskRawSewing.lean`;
`WentworthPlumbingOriginalFullDiskRawNoncentralHomeomorph.lean`;
`WentworthPlumbingOriginalFullDiskRawCentralHomeomorph.lean`;
`WentworthPlumbingOriginalFullDiskRawReciprocalBound.lean`;
`WentworthPlumbingOriginalFullDiskRawReciprocalNodeLimit.lean`;
`WentworthPlumbingOriginalFullDiskRawReciprocalContinuousOn.lean`;
`WentworthPlumbingOriginalFullDiskPropernessReduction.lean`.

All nine were READ BACK from the existing branch, and there are no literal proof declarations `sorry`, `admit`, or `axiom` (a single static scanner match in a comment was corrected). No Lean compilation, kernel elaboration, CI/Actions or axiom-provenance check has been performed. The previous original global corrected ℂ² atlas and locally holomorphic zw=t projection remain SOURCE CANDIDATES, not accepted proof certificates.

### UPDATED ordered remaining mathematical gaps after eleventh bisection

1. **G1C-3E3a-R2 — FIRST OPEN:** prove the ACTUAL full raw original physical sewing `fullRawSewing` jointly CONTINUOUS at the shrinking physical marked seam as t→0 in the CORRECTED five-source t-family topology. Previous stratum-wise continuity is insufficient. Use the newly proved original reciprocal `ContinuousOn W`: construct real original full-raw plus/minus marked chart neighborhoods and continuous node coordinate maps `(z,R(t,z))` and `(R(t,w),w)`, establish their images lie in the TRUE Ω coordinate domain and identify their old physical sewn images with `centralLocalIntoExtended`. Check the other old original fixed-core neighborhoods and glue the source open cover. This is the ONE missing premise for compact-preimage properness.
2. **G1C-3E3a-R4 — CONDITIONAL UNTIL (1):** full sewn compact-preimage properness for arbitrary compact original full-disk subsets including 0. RAW compactness and exact image equality are source candidates; do not claim global properness until raw sewing continuity is proved.
3. **G1C-3E3a-R5 — OPEN:** total corrected extended space Hausdorff/T2; old separate fixed-t and central quotients Hausdorff do not automatically guarantee global T2 across t=0.
4. **G1C-3D3 — OPEN:** actual original central convergent analytic local-ring stalk isomorphism `ℂ{z,w}/(zw)` and original marked-curve analytic normalization, not simply imported Mumford POLYNOMIAL node ring.
5. **G1C-3E3b — OPEN:** analytic flatness/semistability and any stability/genus hypotheses, off-central-node relative regularity.
6. **G1C-3F — OPEN:** exact induced fixed-t analytic fibre topology/atlas comparison with previous original `CutGlued` curves.
7. **G1C-4 — OPEN:** physical original Arakelov/global harmonic Dirichlet solution and signed H¹ Neumann jump on the same globally sewn complex curves.
8. **G2 — OPEN:** original physical primed jump zeta/Fredholm determinant and normalized limiting 1/2.
9. **G3 — OPEN:** actual original BFK/disk determinant with correct zero mode and physical boundary lengths.
10. **G4 — OPEN:** global original Fay/period/prime-form/Arakelov and Polyakov–Alvarez anomaly.
11. **G5 — OPEN:** original Faltings delta degeneration, genus-one normalization and unconditional bosonization coefficient.

**NEXT ITERATION FIRST LEAF:** translate wedge reciprocal uniform continuity into the ACTUAL original full raw projective-curve marked chart neighborhoods, show agreement with the true repaired central node chart physical attachment, then prove `Continuous fullRawSewing`. Discharge the exact conditional compact-preimage theorem only AFTER this real gluing step; address T2/Hausdorff next. Never re-prove the already constructed fixed-t Fourier or Mumford polynomial node.


## LATEST — twelfth G1C bisection (2026-10-12): original FULL physical raw sewing continuous; unconditional compact-preimage source candidate; next global T2

**Canonical chronological audit:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md), twelfth G1C iteration. Start-of-work head `60c44c4f9e30943c002727a485e9a89a0b0f92cd` (a concurrent signed-Haar symmetry source audit existed; not modified or duplicated). The final physical raw sewn-source correction head before writing logs was `746eeaf8d85ed2b69a6cdff3b655ef604bfb63a4`. Commits use `[skip ci]` on the SAME `codex/wentworth-branch`; no Lean/lake compilation, GitHub Actions/CI, new branch or axiom audit. Every new result remains an UNCOMPILED LEAN SOURCE CANDIDATE.

### Previous FIRST GAP and exact mathematical result

The eleventh iteration had a CLOSED physical full-disk original moving-cut raw family over `D × (C_plus⊕C_minus)` with compact raw preimages for any compact D including t=0; an exact, surjective, parameter-preserving REAL `fullRawSewing` to the corrected five-source original family; continuous raw sewing separately on t!=0 and t=0; and a true physical reciprocal function `R(t,z)=t/z` away from z=0, `R(t,0)=0`, continuous on the FULL retained wedge `||t||≤||z||²`, including the node. But `Continuous P.fullRawSewing` across the t→0 shrinking seam had NOT been established, so the full sewn compact-preimage theorem retained precisely that hypothesis.

**The twelfth source iteration eliminates that single premise by proving a genuine local OPEN source cover and physical sewn-point identities, rather than pasting two parameter strata.**

1. **Two ORIGINAL raw marked node-coordinate maps.** On actual positive and negative old projective marked-chart source points satisfying the real cut wedge and original outer bounds, construct respectively `(z,R(t,z))`, `(R(t,w),w)`, prove they lie in the existing corrected analytic node Ω and preserve `zw=t` literally. Each map is jointly continuous by composition of the ORIGINAL old projective complex-curve marked chart with the previously proved physical `ContinuousOn R W`.
2. **Literal full RAW sewn-point equality, BOTH signs and t=0.** The true `fullRawSewing` at each marked source point equals `centralLocalIntoExtended` of that exact original node coordinate. At t=0, R=0 and the old marked inverse chart gives the identical old central Quot curve point, including the common node. At nonzero t, the true retained cut radius forces the positive old raw representative to the physical OUTER half and negative to the INNER half of the previously constructed `jointNeckPoint`. The old actual `jointNeckPoint_outer`/`jointNeckPoint_inner` identify the same original raw prequotient points; no detached annular isomorphism.
3. **Both marked raw source neighborhoods genuinely OPEN in ONE full raw topology.** Restrict the existing OPEN embeddings of the two original curve summands to the CLOSED allowed physical full raw carrier via `Set.restrictPreimage_isOpenEmbedding`. The original marked chart is `ContinuousOn` its old source and the physical R is `ContinuousOn` the true wedge. The two original outer node bounds are therefore relatively OPEN, and their node raw source subtypes embed OPENLY in `FullRawPoints`. Exact sewn-point identity then supplies sewing continuity on each ACTUAL open neighborhood of the original shrinking marked node.
4. **Both unchanged original compact curve fixed exterior products genuinely OPEN in raw full family.** Since balanced radius sqrt(||t||) stays strictly below the fixed initial original old marked disk radius for every full-disk t including zero, every old fixed exterior point is physically retained. Its raw embedding factors through the full positive/negative allowed component and the actual old exterior OPEN subset; it is an OPEN EMBEDDING. Physical sewing on it equals the already independently constructed continuous corrected `extendedPlusCoreIntoTotal`/`extendedMinusCoreIntoTotal` for EVERY complex t.
5. **FIVE true OPEN regions cover ALL raw original points.** The t!=0 stratum covers all noncentral raw points; at zero, every point of each of the two FULL original compact curves is outside the fixed initial marked disk (hence a full old exterior point) or inside that closed disk. Inside, the TRUE old marked hA chart holds and the original coordinate norm ≤R0<exp(b), while R(0,z)=0 gives the other coordinate bound. Hence it lies in one of the OPEN marked raw node neighborhoods.
6. **Full `Continuous fullRawSewing` source-candidate theorem.** For arbitrary target-open U, each raw x in the preimage lies in one of those five OPEN EMBEDDINGS. The corresponding local physical sewing composite is CONTINUOUS, so its preimage of U is OPEN in the source. Its open-embedding image is an OPEN raw neighborhood of x contained in the full sewing preimage. By the five-region cover, the full preimage of every target-open U is OPEN. This is a genuine source-level joint continuity argument across collapsing t=0 seams, not a false closed/open stratum pasting claim.

### Unconditional full-disk compact-preimage theorem candidate

The previously source-proved equation
```
extendedParameter⁻¹(val D)
 = fullRawSewing '' (fullRawParameter⁻¹ D)
```
holds for arbitrary D⊂FullParameter, because the physical sewing is SURJECTIVE and exactly t preserving. For compact D, the raw inverse image is COMPACT in the one fixed full disk×two ORIGINAL compact-curve space, even when D meets/accumulates at zero. The new SOURCE-CANDIDATE continuous `fullRawSewing` therefore makes its image COMPACT. The new `WentworthPlumbingOriginalFullDiskPropernessUnconditional.lean` provides `fullSewn_compactPreimage` and `fullProjection_compactPreimage` WITHOUT a sewing-continuity hypothesis for every compact complex K in the allowed full disk, INCLUDING K containing zero. This proves the specific topological compact-preimage condition at source level; it does NOT yet prove a Hausdorff proper holomorphic morphism or analytic flatness.

### New files and verifiable status

EIGHT new `.lean` modules committed under `RequestProject/Archimedean/`:

- `WentworthPlumbingOriginalFullDiskRawMarkedNodeCoordinates.lean`
- `WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing.lean`
- `WentworthPlumbingOriginalFullDiskRawPlusMarkedOpenEmbedding.lean`
- `WentworthPlumbingOriginalFullDiskRawMinusMarkedOpenEmbedding.lean`
- `WentworthPlumbingOriginalFullDiskRawFixedCoreOpenEmbedding.lean`
- `WentworthPlumbingOriginalFullDiskRawFiveRegionCover.lean`
- `WentworthPlumbingOriginalFullDiskRawSewingContinuous.lean`
- `WentworthPlumbingOriginalFullDiskPropernessUnconditional.lean`

All eight were read back from the SAME branch; static source scan found zero literal declaration-line `sorry`, `admit`, or `axiom`. Two focused source fixes addressed a self-import in the negative marked raw module and removed an incorrect blanket `change ... at *` on the negative reciprocal identity. These are only source edits and static checks, NOT Lean elaboration or kernel proof certificates. No CI/Actions or compilation occurred.

### UPDATED remaining-gap order — next iteration begins at true global T2

1. **G1C-3E3a-R5 — FIRST OPEN: TOTAL Hausdorff/T2 of the corrected original full-disk sewn family.** A continuous surjective image of a compact Hausdorff raw parameter slice need not be Hausdorff. Individual original fixed-t sewn fibres, central original marked Quot, and locally Euclidean relative charts are source candidates separately; global separation still requires a genuine theorem. Next bisection: characterize the ACTUAL full-disk physical raw equivalence on a common compact base slice as diagonal plus the positive/negative moving-balanced physical seam pairings for t!=0 plus EXACTLY the two original marked centers at t=0. Prove the relation is CLOSED, especially as t→0: real seam coordinate radii are sqrt(||t||) and therefore both approach the original two marked centers. Then compare the REAL corrected five-source sewn topology with the induced closed-relation quotient topology, or prove direct global separation using the actual original plus/minus core/node chart cover. Do not infer total T2 from raw compactness.
2. **G1C-3D3 — OPEN:** genuine central analytic sheaf local-ring identification with convergent `ℂ{z,w}/(zw)` and old original two projective marked-curve analytic normalization, not merely the earlier Mumford polynomial ring.
3. **G1C-3E3b — OPEN:** analytic flatness and semistability, proper **holomorphic** morphism after T2 and analytic sheaf, relative smoothness away from the marked node, stability/genus hypotheses if required.
4. **G1C-3F — OPEN:** exact agreement of earlier original separately constructed fixed-t sewn quotient complex fibre topology/atlas with fibre induced by the ONE corrected full-disk total analytic structure.
5. **G1C-4 — OPEN:** physical global original Arakelov harmonic Dirichlet extensions, signed outward normal/H¹ trace and actual sewn Neumann jump.
6. **G2 — OPEN:** genuine original primed Neumann jump spectral determinant, relative trace/zeta and limiting normalized 1/2.
7. **G3 — OPEN:** original BFK/disk determinant, physical zero mode/length conventions.
8. **G4 — OPEN:** global original Fay/period/prime-form/Arakelov and Polyakov–Alvarez anomaly on the SAME degeneration.
9. **G5 — OPEN:** actual Faltings delta/genus-one anchor and unconditioned bosonization normalization.

**Mathematical accounting:** the previous first gap `Continuous P.fullRawSewing` is **SOURCE-CANDIDATE FILLED** and its one-premise compact-preimage reduction is now an **UNCONDITIONAL SOURCE-CANDIDATE**. Neither can be described as kernel-certified because user prohibits Lean/lake compilation. Next mathematics is global T2/closed moving physical equivalence graph; do not redo raw compactness, already sourced two-variable atlas, old Haar multiplier, or the Mumford polynomial node algebra.


## LATEST — thirteenth G1C bisection (2026-10-12): original full physical seam kernel + genuine quotient + global T2

**Authoritative updated per-iteration gap list:** [WENTWORTH_ITERATION_GAP_LOG.md](WENTWORTH_ITERATION_GAP_LOG.md), thirteenth G1C iteration. Starting head `487b57aae5252ac17c3b56a33d027a2de9504bd0`; last mathematical source head before logs `d220624aa6031495f9a3295659ff631f27e91194`. FOURTEEN new source-only original geometry Lean modules committed on existing `codex/wentworth-branch`, with a few targeted corrections, all `[skip ci]`. No Lean/lake compilation, GitHub Actions, axiom audit or branch creation. Static direct GitHub read-back confirmed all 14 modules and zero literal `sorry`/`admit`/`axiom` declaration lines. **Every theorem is an UNCOMPILED SOURCE CANDIDATE, not kernel-verified.**

### Bisection of the preceding FIRST mathematical gap

The prior twelfth round had the true original full-disk complex relative atlas, locally holomorphic t=zw projection, actual continuous SURJECTIVE physical moving-cut raw→sewn map, and source-level unconditional compact inverse images for all compact original parameter sets including t=0. But the corrected sewn target's **global Hausdorffness** was NOT a consequence of those results: a continuous quotient of compact Hausdorff raw slices can still fail T2.

This round split global T2 into three logically independent checks, each now populated with a source-level mathematical theorem candidate:

**(1) Exact FULL original physical equivalence and its CLOSED graph.** Reuse the previously source-built fixed-t `CutGlued` theorem `inclPlus_eq_inclMinus_iff`: same-component original curve points do not collapse; opposite components are identified only on the balanced physical reciprocal seam. At t=0 the old central `Quot` identifies EXACTLY the two unchanged original marked centers. Construct a SINGLE full-disk complex seam coordinate space
```
(t,z,w): t∈D,  ||z||=||w||=sqrt(||t||),  z*w=t.
```
It is CLOSED in the jointly varying complex coordinate product, and its restriction above any compact parameter set K is a CLOSED subset of `K×closedBall(0,R0)^2`, hence COMPACT. The old original marked inverse charts map it continuously into the SAME allowed two-original-curve raw carrier. At t=0 its only point is (z,w)=(0,0); at t!=0 it exactly parameterizes both ends of the actual old matched seam. The old angular-pair classification provides the CONVERSE that every opposite-component equal `fullRawSewing` class comes from one of these physical complex triples. The ENTIRE full physical sewing kernel is therefore exactly the diagonal plus BOTH oriented compact seam images. Its restriction over compact K is COMPACT and CLOSED in the raw Hausdorff product. Distinct raw parameter pairs are automatically outside the kernel; for same-parameter pairs, local compact base neighborhoods allow the compact-base closedness to be promoted to **GLOBAL `fullRawSewingKernel_isClosed`** without an invalid infinite-union argument.

**(2) Physical quotient topology equals the CORRECTED five-source sewn topology.** A closed raw relation does NOT imply target Hausdorffness if the target was given a different coarser topology. The corrected sewn family uses the old noncentral Quot, original central Quot, node Ω, and TWO original full-disk curve cores. The old and central quotient and both unchanged curve-core sources have the necessary exact open-preimage comparisons. The nontrivial NODE Ω case is handled by the two CLOSED physical halves `Ω_plus={|w|≤|z|}`, `Ω_minus={|z|≤|w|}`: together they cover Ω, including its original central axes; each has a continuous original raw section given by `(t=zw,oldPlusMarkedChart.symm z)` or `(t=zw,oldMinusMarkedChart.symm w)`, and the physical full sewing of each equals the corrected Ω node attachment point even at zero. If a target subset V has an OPEN full raw sewing preimage, then its node-chart preimage is OPEN on BOTH closed sectors, and by the finite CLOSED cover test OPEN on Ω. All FIVE corrected source preimages are therefore OPEN, giving
```
IsOpen V  ↔  IsOpen (fullRawSewing⁻¹ V)
```
and `fullRawSewing_isQuotientMap`. This does NOT assume a continuous global node raw section (which would be inappropriate along the physical seam).

**(3) CLOSED physical quotient and global T2.** For any CLOSED raw A and compact parameter K, its sewing saturation over K is the SECOND projection of the COMPACT kernel over K intersected with the CLOSED original first-coordinate requirement `x∈A`. It is therefore COMPACT/CLOSED in the actual original RAW Hausdorff carrier. Use local compact complex-parameter neighborhoods to promote this to GLOBAL CLOSED saturation, not an incorrect infinite union of closed sets. The proven physical quotient-topology equality then makes the literal `fullRawSewing` a CLOSED quotient map.

Each real original sewn equivalence class is CLOSED because the complete physical kernel graph is globally closed. It is COMPACT because physical sewing preserves the exact complex parameter, so each class lies in an ORIGINAL compact raw single-t fibre; being closed inside that compact original fibre, it is compact. For two distinct sewn total-space points, their raw preimage classes are disjoint compact subsets of the Hausdorff original raw carrier. Use `SeparatedNhds.of_isCompact_isCompact` to obtain disjoint open RAW neighborhoods, then the complement images under the CLOSED quotient map give disjoint OPEN neighborhoods in the actual corrected sewn family. This is the SOURCE-CANDIDATE global theorem
`originalExtendedTotal_t2Space_repaired : T2Space P.ExtendedPoints`
for the SAME original t-varying two-projective-curve sewing and original marked central Quot. No direct T2 assumption on the target was used.

### Exact fourteen new modules

All under `RequestProject/Archimedean/`:

1. `WentworthPlumbingOriginalFullDiskSeamCoordinatesCompact.lean`
2. `WentworthPlumbingOriginalFullDiskSeamRawGraphCompact.lean`
3. `WentworthPlumbingOriginalFullDiskSeamRawPairSameSewing.lean`
4. `WentworthPlumbingOriginalFullDiskSewingNoncollapse.lean`
5. `WentworthPlumbingOriginalFullDiskSeamConverseNonzero.lean`
6. `WentworthPlumbingOriginalFullDiskSewingKernelExact.lean`
7. `WentworthPlumbingOriginalFullDiskSewingKernelCompactClosed.lean`
8. `WentworthPlumbingOriginalFullDiskNodeClosedSectorRawSections.lean`
9. `WentworthPlumbingOriginalFullDiskNodeSectorRawSameSewing.lean`
10. `WentworthPlumbingOriginalFullDiskNodeQuotientOpenTest.lean`
11. `WentworthPlumbingOriginalFullDiskSewingQuotientTopology.lean`
12. `WentworthPlumbingOriginalFullDiskSewingKernelGloballyClosed.lean`
13. `WentworthPlumbingOriginalFullDiskSewingClosedMap.lean`
14. `WentworthPlumbingOriginalFullDiskExtendedHausdorff.lean`

All 14 read back from GitHub; no literal `sorry`, `admit` or `axiom` declarations on new source lines. Two source-only corrections addressed the balanced circle nonnegativity API guess (`Real.sqrt_nonneg` now used) and the proper dependent `Sigma` quotient equality extraction in old fixed-t same-side noncollapse. **NO compilation/kernel certification**, and these source candidates may contain tactic or dependency errors.

### UPDATED ordered remaining gaps after thirteenth iteration

1. **G1C-3D3 — FIRST MATHEMATICAL OPEN LEAF:** actual ORIGINAL central analytic local RING / sheaf identification with convergent `ℂ{z,w}/(zw)` and normalization by the two unchanged old projective marked curves. The corrected global original total `IsManifold ℂ²`, holomorphic parameter, T2/Hausdorff and compact parameter inverse-image statements are now SOURCE CANDIDATES, but none automatically gives this singular central-fibre analytic stalk. Distinguish polynomial Mumford `NodeRing ℂ 0 = ℂ[x,y]/(xy)` from the actual convergent analytic germ. Build the local analytic structure sheaf of the zero locus of t in the exact Ω chart and the multiplication ideal; prove its stalk is `ℂ{z,w}/(zw)`, with the normalization map matching the unchanged original plus/minus marked inverse charts.
2. **G1C-3E3b — OPEN:** analytic relative flatness/semistability and proper **HOLOMORPHIC morphism**, relative smoothness outside the central node, and any original genus/stability assumptions. Do not simply relabel compact-preimage+T2 as a certified proper flat analytic morphism.
3. **G1C-3F — OPEN:** exact identity of old separately constructed fixed-t projective-curve `CutGlued` topology/analytic charts with fibres induced from the corrected full analytic family. Source-level old/family maps exist but the induced analytic isomorphism is not complete.
4. **G1C-4 — OPEN:** original physical full Arakelov/global harmonic Dirichlet extension and signed normal/H¹ trace boundary geometry on the actual sewn compact curves.
5. **G2 — OPEN:** real original primed jump determinant, relative trace/zeta/Fredholm and normalized factor 1/2.
6. **G3 — OPEN:** actual original BFK/disk determinant with precise zero mode, metric, length and normalization.
7. **G4 — OPEN:** original Fay/period/prime-form/Arakelov and Polyakov–Alvarez anomaly on SAME proper relative family.
8. **G5 — OPEN:** real Faltings delta, genus-one normalization and full unconditioned Wentworth bosonization coefficient.

**NEXT first mathematical bisection:** Convergent analytic local ring of the corrected original central node, with actual original marked curve normalization, not the detached Mumford polynomial node ring. The induced fixed-t analytic fibre comparison G1C-3F is an independent viable follow-on. Do not reproduce the completed source-level full-disk raw compactness, closed equivalence or quotient topology. All results remain UNCOMPILED Lean SOURCE CANDIDATES; no false kernel-certification claims.
