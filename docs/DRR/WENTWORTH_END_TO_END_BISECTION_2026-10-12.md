# Wentworth end-to-end dependency bisection

Prepared 2026-10-12 against Wentworth `82252b1a9beac85eff2c614e54b05789f5e456ba` and inspected main `370dc6123fced6627e99d583ba26d33aa01950a7`. This audits mathematical dependencies, not just compiler failures. Parshin is excluded from inspection, builds and integration.

## Evidence labels

- **Checked producer:** an exact-source prior receipt or restored-kernel check proves the stated result, within its actual hypotheses.
- **Conditional consumer:** a theorem derives a later conclusion from explicit analytic/geometric inputs; checking the implication does not construct those inputs.
- **Candidate:** current source exists but the relevant closure has not been validated here. This does not assert that every historical commit was never compiled.
- **Missing actual producer:** the required original geometric object or identity is not produced at the inspected interface. A numeric field or a premise bearing its name is not its construction.

Primary endpoints: [W08 Theorem 1.3 and its proof chain](https://math.umd.edu/~raw/papers/bose.pdf), [W12 Theorems 1.1–1.2 and Corollary 1.1](https://math.umd.edu/~raw/papers/det.pdf), and [Addendum Propositions 3.1, 3.3](https://math.umd.edu/~raw/papers/CAG-Addendum.pdf). See the [paper roadmap](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md) for exact printed numbering and normalization cautions.

## 1. Theorem 1.3: reverse tree

The endpoint concerns the genus constant attached to the **original Arakelov determinant and Faltings invariant**, not the definition of `wCg`.

1. **Genus recurrence + genus-one evaluation → Theorem 1.3.**
   - Conditional consumers: [`WentworthReversePositiveGenus.coefficient_for_all_positive_genera`](../../RequestProject/Archimedean/WentworthReversePositiveGenus.lean) and [`WentworthReverseGenus.coefficient_from_splitting`](../../RequestProject/Archimedean/WentworthReverseGenus.lean). The latter additionally uses the formal genus-zero anchor.
   - Missing actual inputs: the surface-independent original determinant/delta relation, original genus-one evaluation, and recurrence on actual degenerating surfaces.
   - [`WentworthConstants_Bosonization`](../../RequestProject/Archimedean/WentworthConstants_Bosonization.lean) explicitly assumes `bosonizationCgRelation` or `bosonizationAgIdentity`.
2. **Delta degeneration (Theorem 1.7) + determinant degeneration (Proposition 5.1) → recurrence.**
   - Consumer: `WentworthReverseGenus.splitting_from_delta_and_logQ_limits`.
   - Delta half: first construct the genuine normalized degenerating family and attach the original delta invariant; its actual asymptotic remains an input. Jorgenson's checked genus-two theta-series identity does not supply this arbitrary-genus family.
   - Determinant half divides into the four branches below.
3. **BFK/small-disk gluing + Euclidean disk determinant + jump limit + full anomaly → Proposition 5.1.**
   - Consumers: [`WentworthReverseProposition51.logQ_prop51_from_disk_jump_anomaly`](../../RequestProject/Archimedean/WentworthReverseProposition51.lean), [`WentworthForwardReverseJumpBridge.logQ_prop51_from_forward_jump_ratio`](../../RequestProject/Archimedean/WentworthForwardReverseJumpBridge.lean), and [`WentworthReverseAssembly.separating_recurrence_from_primary_gates`](../../RequestProject/Archimedean/WentworthReverseAssembly.lean).
   - The first visibly assumes the gluing identity, vanishing gluing defect, disk limit, jump limit, and anomaly limit. The bridge converts the actual ratio limit to a logarithmic limit; it still assumes that ratio limit.

### 1A. Boundary and determinant half

**A1. Original exterior boundary realization.**

- Checked: constrained minimizer, original Euler equation, local/global harmonic regularity and smooth cutoff realization. The last original-geometry endpoint is `ComplexFibreScalarDirichletExteriorRealization.complexFibreScalarDirichletSmoothDatum_exterior_realization`; see its [published exact-source receipt](../../verification/wentworth-actual-exterior-smooth-realization-20261011/receipt.json). It does not assert all boundary values are realized.
- Next candidate chain: `ComplexFibreSmoothRealSingleTraceAnchor` → `ComplexFibreCompletedAnnularRealTraceLocality` and `ComplexFibreDirichletBoundaryRealTraceZero` → `ComplexFibreDirichletOuterRealTraceApproximation` → [`ComplexFibreHarmonicExteriorRealTraceDensity.complexFibreActualSmoothHarmonicExteriorRealTrace_dense`](../../RequestProject/Archimedean/ComplexFibreHarmonicExteriorRealTraceDensity.lean) → `ComplexFibreHarmonicExteriorRealTraceFullDensity`.
- The anchored trace and locality arguments retain the actual area-L2 restriction; approximation uses a derivative-only bound, not a supplied uniform full graph norm.
- Restored-kernel progress: `WentworthRoundDiskRadialTraceEnergy` and its four recursive axiom reports passed. Twelve indispensable trace/energy producers and audits also have source-matched selected main receipts; nineteen exact source repairs were reused. The first permitted trace turn completed 119 exact-source compiler invocations with zero compiler failures before a coordinated source-refresh interruption. Latest main also supplied the checked [annulus-trace energy repair](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/370dc6123fced6627e99d583ba26d33aa01950a7/RequestProject/Archimedean/WentworthLogPolarAnnulusTraceEnergy.lean), which was adopted only after that captured boundary.
- The current candidate repair adds a missing defining import and identifies two definitions of the actual pointwise-real Haar projection. It adds no density or solvability premise. The full real-density closure is still under check.

**A2. Real L2 density → correct operator domain.**

- Checked: [`ComplexFibreExteriorContinuationClosure`](../../RequestProject/Archimedean/ComplexFibreExteriorContinuationClosure.lean) extends the norm-at-most-one outer restriction to the closure of its actual inner trace range, preserving the mean. Latest main's producer/audit are byte-identical to the accepted Wentworth copies.
- After A1, identify that closure with the actual real Haar-L2 subspace, then complexify the outer restriction. The bounded direction is **E inverse**, not inward continuation E.
- **First missing stronger mathematical producer:** prove that the original exterior domain is an H1/absolute-Fourier-derivative graph core, or prove an equivalent genuine maximal-domain theorem.
- [`ComplexFibreGeometricExteriorDtNSobolevCore`](../../RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNSobolevCore.lean) proves membership of each original graph pair in H1. It does not prove H1 density. Closedness, symmetry, positivity and bounded-defect candidates do not promote L2 density to graph-core density.
- **Narrower bisection leaf:** [`ComplexFibreGeometricExteriorDtNShiftDefect.complexFibreActualExteriorRealDtNClosedShift_surjective_of_weakRobin_regularity`](../../RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNShiftDefect.lean) explicitly requires `hRegular`: every original weak Robin defect lies in the minimal closed geometric domain. The same file reduces this to regularity of only the actual adjoint’s negative-one eigenvectors. Proving this original-surface elliptic fact would remove the shifted-range obstruction; it must not remain an assumed premise. `ComplexFibreGeometricExteriorDtNProjectedRobin` constructs the projected solution and its genuine orthogonal residual, but does not prove that residual vanishes.

**A3. Actual collar formula → Proposition 3.5.**

- Original-object candidates: `ComplexFibreGeometricExteriorTwoCircleFourier`, `ComplexFibreGeometricExteriorDtNFourierCoefficientBridge`, `ComplexFibreGeometricExteriorDtNFourierTransport`, and the bounded-remainder files. They must be checked and identified on A2's genuine maximal domain.
- Reuse actual disk DtN and Fourier multiplier algebra. [`WentworthForwardSignedHaarComposedNuclear`](../../RequestProject/Archimedean/WentworthForwardSignedHaarComposedNuclear.lean) is a candidate series estimate for a supplied bounded complex operator.
- Missing attachment: that operator must be the actual uniform E inverse, and the series must equal the actual geometric jump remainder. Neither an abstract operator nor a one-sided mode model supplies it.

**A4. Proposition 3.5 → Corollary 3.6.**

- First missing spectral producer: construct/identify the actual geometric jump operator and its regularized determinant, with its constant mode and trace-class perturbation continuity.
- Remaining leaves: conformal invariance of determinant divided by boundary length, the actual zeta value at zero, and the actual determinant of `2|V|`.
- [`WentworthForwardJumpHalf.jumpModelNormalizedDet_eq_half`](../../RequestProject/Archimedean/WentworthForwardJumpHalf.lean) proves model endpoint arithmetic from supplied Riemann-zeta special values. It does not prove the geometric determinant limit.

**A5. Gluing and disk normalization.**

- First missing actual producer for Proposition 2.5: scalar BFK determinant gluing on the original pieces/boundary operator (Theorem 1.8). `hGluing` in the Proposition 5.1 consumer is the recipient of this result, not its proof.
- Independent disk leaf: identify the Euclidean Dirichlet disk determinant with the actual Riemann-zeta derivative evaluation. The free `ζd` and `diskLogConstant` do not produce that spectral evaluation.
- Polyakov–Alvarez for original conformal metrics enters both gluing and the anomaly half. Closed-fibre heat/zeta infrastructure is not automatically a Dirichlet-boundary determinant or a BFK theorem.

### 1B. Plumbing, Arakelov metric and anomaly half

**B1. Genuine normalized family → Lemma 4.9.**

- First missing actual producer: original separating plumbing family, normalized abelian differentials, cycles and period integrals; then identify its local coefficient family, common Cauchy bounds and opposite-component specialization.
- Coefficient-family candidates: `WentworthReverseAnalyticFamily49`, `WentworthReversePlumbingTransition49`, `WentworthReverseFayNormalConvergence49.fay_analytic_quotients_from_bounded_Laurent_germ`, `WentworthReverseFayUniformPolydisk`, and `WentworthReverseFayHolomorphicParameter`.
- These address actual infinite sums, analytic division and holomorphic parameter dependence **given** coefficient/germ inputs. They do not construct the original family, and their current proof closures remain to be validated here.
- Reuse Jorgenson's now-checked integer-shear theta factorization as a series identity. Its owner explicitly retains the compactification, cut-cycle, period-comparison and arbitrary-genus degeneration gaps.

**B2. Periods/canonical measure + prime form → Proposition 4.6.**

- Conditional recipient: `WentworthReverseActualPeriodMass53.canonical_mass_from_complex_period_degeneration` and inverse-period/block-bound files. They consume actual period degeneration and positivity data that B1 must produce; arbitrary matrices named as periods are insufficient.
- Parallel missing producer: actual prime form and uniform plumbing asymptotics (Lemma 4.18), including the cross-component and derivative terms, from actual theta/period geometry.
- Main supplies normalized fixed-pole Green, regular part, off-pole Laplacian and original Cartier coefficient. Reuse them. Remaining identification: the density is the original canonical Arakelov measure and the function varies in the original plumbing family with uniform estimates. Fixed-fibre regularity alone is not Proposition 4.6.

**B3. Full conformal anomaly → Lemma 5.2.**

- First missing identity: Polyakov–Alvarez for original spectral determinants/metrics, not a scalar definition of an anomaly.
- Its evaluation splits into curvature integral, gradient energy, geodesic-curvature boundary integral, and outward-normal derivative integral. B1/B2 must supply their actual metric and derivative bounds.
- Consumers: `WentworthReverseAnomaly.anomaly_lemma52_from_four_terms`, `WentworthReverseNormalFrom424.normal_58_from_424_and_stokes`, and `WentworthReverseAssembly58.separating_recurrence_from_mass_and_curvature`.
- The complete normal term is essential. Coefficient cancellation does not establish those original integral limits.

## 2. W12 and Addendum major endpoints

This is a separate branch, not a corollary of scalar trace density.

1. **W12 Theorem 1.1:** first construct the genuine Dolbeault problem with framed real Alvarez boundary conditions, its boundary/jump spaces and spectral regularizer; then prove determinant gluing. Scalar exterior analysis is useful but does not supply this line-bundle theorem.
2. **W12 Theorem 1.2 / Corollary 1.1:** actual point insertion, determinant-line comparison and admissible metrics, together with W12 gluing, must produce the precise `2π` insertion isometry/Fay constants. Faltings/main supply actual local Green/Cartier coefficients and insertion scalar algebra. The next original-object step reported by Faltings is point-fibre frame descent/determinant insertion, followed by actual norm cancellation.
3. **Addendum Proposition 3.1:** treat `K → K(q)` through the actual family and small-eigenvalue limit. A recurrence under H1-vanishing does not prove this exceptional-cohomology case.
4. **Addendum Proposition 3.3:** iterate actual metric insertion, identify the original theta/determinant expression, and evaluate the Deligne constant. [`WentworthInsertionTelescope.twoPi_insertion_telescope`](../../RequestProject/Archimedean/WentworthInsertionTelescope.lean) is a conditional scalar consumer. `WentworthConstants_Bosonization.bosonization_log_form` still assumes the analytic identity.
5. Preserve the original roadmap's convention comparison and printed-discrepancy notes. A universal constant is not the fibre-dependent Quillen/L2 anomaly.

## 3. Exact DRR metric seam

The halves meet on the genuine Mumford/Deligne isomorphism. Main's `ArithmeticDRRIsometry_Lemma6.arithmeticDRR_isometry_quillen` uses a modeled line with supplied `logT` and a supplied Faltings correction; `ArithmeticDRRIsometry_Lemma7.gaga_det_defect_log_scalar` consumes an already supplied metric-comparison scalar. They are cocycle/bookkeeping consumers, not geometric metric identifications.

Wentworth must identify the original determinant and Faltings/Deligne metrics under that actual isomorphism, with the correct insertion normalization and universal constant. Mumford's algebraic isomorphism and Faltings' original insertion/Green metric work are complementary producers. Renaming a premise does not close the analytic side.

## 4. Next minimal critical-path proof

1. Finish the running permitted trace check; retain exact successful closures and bisect broad import/declaration failures without raising caps.
2. Complete anchored trace/locality/approximation and **real L2** density; identify the completed actual outer restriction and complexify it.
3. Prove the separate original H1 graph-core/maximal-domain result before claiming Proposition 3.5. The smallest identified alternative leaf is the original weak-Robin/negative-one-adjoint-defect regularity premise above, then actual domain identification.
4. Attach the actual collar/jump remainder, then determinant continuity/normalization for Corollary 3.6.
5. On the other half, reuse published Green/theta results while constructing the actual normalized plumbing family. Do not expand more scalar assembly layers ahead of original-object producers.

A permitted trace success is neither a whole permitted-branch build nor a paper-level major theorem. The current bisection selects indispensable actual producers rather than assuming the missing analytic identities.

## 5. Source-bound update, 11:17 UTC

The original preparation heads and build counts above are historical. At preparation the remotely verified Wentworth head was `5376ba101ef6eb20ee746eb4f7a8f110da856af1`; this update compares the selected trace inputs against main `6c80a553a5042bda35c0864f91a40042325870d8`. No whole-branch build or major paper theorem is asserted.

### Boundary-domain bisection, A2

The literal closed complex chart graph now supplies its own common compact-smooth approximation, actual real Cartesian weak derivatives, nonlinear logarithmic weak derivatives, and odd reflected weak derivatives. The final original odd attachment is published with its ordinary recursive audit in [the exact checkpoint](../../verification/wentworth-original-odd-weak-partials-20261012/receipt.json). The preceding [reflection checkpoint](../../verification/wentworth-weak-radial-reflection-20261012/receipt.json) proves restricted-area reflection and the actual normal/tangential signs. These hypotheses refer to the independently defined original chart graph, rather than a supplied H1 field.

The next geometric leaf remains unweighted original global-scalar localization with the original zero-inside-disk condition. The already proved global graph recovery yields partition-weighted frame coefficients. Two routes are being compared: (a) use the original scalar smooth graph core, the uniform area anchor, and global real-energy bound to construct the local field from one smooth sequence; (b) prove compact smooth multiplication in the original closed chart graph, then locally divide its actual nonvanishing partition/frame coefficient. Route (b) still needs scalar-area representative identification and transport from the positive partition chart to the fixed chart defining the circle. Neither route's required equality is assumed as a replacement premise.

Only original finite-Fourier boundary data need smooth boundary realization to obtain a dense Fourier core. The existing genuine disk modes are harmonic. After the local weak zero-Dirichlet reflection argument and interior regularity are attached, compactness of the circle must produce a genuine common collar, then the original global exterior realization. This is a narrower target than asserting regularity of all L2 boundary data, and it still does not turn real L2 density into H1 graph density.

The [actual distributional curl-compatibility producer and its four-report ordinary audit](../../verification/wentworth-actual-weak-curl-20261012/receipt.json) now pass. The complementary angular chart remains a candidate under its separate repaired check. The principal injective logarithmic strip alone does not cover the full geometric circle.

### Real L2-density bisection, A1

The actual exterior realization at `eaad3660` remains reusable. The necessary annulus-energy, collar-L2, exact main radial-mass and original CircleAbsD prerequisites have current local successful checks. Radial mass has four ordinary standard-only reports. Exact comparison discovered old local copies of selected main trace/anchor producers, so thirteen relevant source/audit files were replaced byte-for-byte from the checked main receipt, with every prior byte preserved. Files awaiting their separate local gates are not included in a completed publication merely because main has a receipt.

The isolated real-density source closure has 380 project files, 259 shared with the common narrow analytic lineage. Read-only recursive donor qualification currently accepts 158 exact families and holds 222. These counts describe available source-bound artifacts, not counts of mathematical theorems or historical compilation claims. No artifact transfer or compiler call has yet run in that isolated source-only overlay. Common-input checking is shared with the Faltings owner in bounded dependency-ready groups. The next pure geometric density leaf is the actual round-disk radial-average mass/energy anchor, followed by the original completed trace locality/approximation chain as its shared dependencies become ready.

### Reuse on the other half

Jorgenson's published arbitrary-genus [theta/Fubini and one-node limit checkpoint](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/abfaf6aecead39de6cd10db9895254343feb1b4d/verification/jorgenson-finite-theta-one-node-20261012/summary.json) improves the earlier genus-two series input. It remains a theorem about genuine series under specified coefficients and coercivity. The original marked plumbing family, its period identification, and the original Faltings delta degeneration are still the missing geometric producers on B1/B2. The analytic DRR metric seam and the exact Proposition 3.5 → Corollary 3.6 → Proposition 5.1 → Theorem 1.3 chain above are unchanged.
