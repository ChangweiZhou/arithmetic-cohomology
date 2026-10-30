# Review of origin/codex/faltings-branch for FRR (read-only, 2026-10-30)

I compared the two branches read-only, using only `git show`, `git diff`, `git log` and `git ls-tree`. Scratch files are in `/tmp/claude-0/-home-user/439dba46-ea27-5371-8799-7c0ca3c27f90/scratchpad/codexrev/`; that directory holds the extracted Codex sources (`src/`), the receipts (`receipts/`) and the hash-comparison scripts. Codex's paths and line numbers below are on `origin/codex/faltings-branch` (339be6407). Ours are on HEAD (5204d7c0f), which is the exact commit Codex says it reviewed.

**Bottom line:** Codex has already proved, sorry-free, the finite residue duality (F) for the scalar c′ = det Tr(β·ρω), plus an Archimedean determinant identity for c′ in its own native metric. Its arithmetic-degree theorem is essentially our `actualRRHorizontalConstant_canonical_restriction` with Codex's definitions in place of ours. It does not touch our endpoint, horizontal insertion or hConnected. Porting it is plumbing, but there are four concrete obstacles, listed in section 4.

## 1. Codex results

### Global evidence
- **Source scan:** no `sorry`, `admit`, `axiom`, `native_decide` or `opaque` in any of Codex's added `.lean` files (186 in `rr/` plus RequestProject and verification audits).
- **Axiom logs:** across 3,472 committed logs (43,850 `depends on axioms` lines), every report is a subset of {propext, Classical.choice, Quot.sound}. No `sorryAx` appears anywhere.
- **Receipts:** every source hash in the canonical-supported-degree closure (675 sources) matches the branch.
- **Not a plain `lake build`.** The branch `lakefile.toml` roots only 15 of Codex's modules. The newer modules were compiled per file in a `/private/tmp/...` fixture through an "owner-faltings wrapper". Codex files call `mkPrivateNameCore` with an `rr.FaltingsRR…` module prefix (about 56 uses in 9 files). That only resolves if the module was compiled under the name `rr.X`. I infer, without having built it, that these files will not elaborate under our `FaltingsRR` library (srcDir `rr`, module name `X`).

### Theorem by theorem

| Result | Name (Codex file:line) | What it states | Hypotheses | Evidence |
|---|---|---|---|---|
| Tate duality over a DVR | `traceDual_eq_jacobian_inv` (`rr/FaltingsRRResidueDualityTate.lean:159`) | trace dual of B equals J⁻¹·B | takes the fibre-primitivity input hF as a premise | compiled; our file differs by a 9-line repair (scalar-tower rewrites, namespace, `hcancel`) |
| Complete-intersection duality | `traceDual_eq_jacobian_inv_of_completeIntersection` (`FaltingsRRResidueDualityCompleteIntersection.lean:24`) | c ∈ traceDual_A(1_B) ⇔ φ(det Jac)·c ∈ B | square CI presentation (φ surjective, kernel spanned by f, index match e), B finite, generic span, J ≠ 0; hF is derived, not assumed | complete-intersection receipt |
| Jacobian nonvanishing | `actualHorizontalRationalResidueJacobian_ne_zero` (`FaltingsRRActualResidueCotangent.lean:194`); `actualHorizontalResidue_exists_nonzeroJacobianChart` (`FaltingsRRActualResidueJacobianAtlas.lean:16`) | J ≠ 0; every point of E has a chart with J ≠ 0 | chart data only | residue-cotangent (38 reports), residue-h0 (51 reports) |
| Residue H0 lattice | `actualHorizontalResidueH0DetData` (`FaltingsRRActualResidueH0Lattice.lean:58`); `actualHorizontalResidueH0Image` (`…GlobalLattice.lean:119`, injective, `_isLattice` at `:178`) | H0 of ω(E)\|_E, embedded by the coefficient/J residue map, is a lattice | chart (k, V) | residue-h0, residue-global |
| Chart independence of the residue | `actualHorizontalGlobalJacobianResidue_independent`, `…H0Image_independent` (`…ResidueGlobalIndependence.lean:46,81`) | residue map and its image are independent of normal, PN, Cartier and affine chart choices | none beyond charts | residue-global-map-independence |
| Trace dual, local | `…H0Image_arithmetic_traceDual` (`…ResidueArithmeticSpan.lean:105`) | span over A_P of the residue image = trace dual of the localized order | P ≠ ⊥, chart | residue-arithmetic-trace-dual |
| Trace dual, global product | `actualHorizontalResidueH0Image_globalTraceProduct` (`…GlobalTraceProduct.lean:108`) | span{c′}·det(r, Γ(E,O))·det(s, image) = 1 for all bases r, s, with c′ = `determinantScalar s r.dualBasis traceForm` | chart only; no duality or pairing premise | residue-global-trace-product |
| (F) on native lattices | `actualHorizontalSupportedResidueTraceScalar_product` / `_normProduct` (`…ResidueSupportedNormProduct.lean:51,91`) | span{c′}·DB′·DW = 1, and ∏‖σc′‖^mult · N(DB′)·N(DW) = 1 | chart only | residue-native-trace-norm-product |
| Native point metric (chart-defined) | `actualHorizontalResiduePointGreenCore` (`…ResiduePointGreenCore.lean:75`) | ‖v‖ = \|coord(v)/J(p)\| · ∏_{j≠i} G(p_j, p_i), a definition | chart | — |
| Point metric isometry | `actualHorizontalResiduePointCoordinateIsometry` (`…ResiduePointMetricIsometry.lean:35`) | isometry onto ℂ built from the core just defined; no isometry is assumed | chart | — |
| Point metric chart independence | `actualHorizontalResiduePointGreenCore_norm_independent` (`…ResiduePointMetricIndependence.lean:39`) | the core's norm does not depend on the arithmetic chart | two charts | — |
| Native point Gram | `actualHorizontalSupportedResidueTraceScalar_native_gram_volume` (`…ResidueNativePointGram.lean:188`) | ∃ support order with \|det U\|·√det G_W = \|σc′\|·∏_a OtherG(a) | P, A, hConnected, chart | residue-native-point-gram (16 reports) |
| Finite + Archimedean cancellation | `actualHorizontalNativeResidueArithmeticDeterminantDegree` (`…ResidueNativeArithmeticDegree.lean:39`) | log N(DB′) + log N(DW) + Σ_w mult·(log\|det U\| + log√det G_W) = Σ_w mult·Σ_a log OtherG(a) | **hConnected is a premise**, plus P, A, chart | TargetAudit.log shows exactly propext, choice, Quot.sound |
| Green coordinate covariance | `actualGreenResidue_rescaling`, `_rescaling_norm`, `_chart_norm` (`…GreenCoordinateCovariance.lean:110,123,132`) | the Green regular part shifts by −log\|a\| under z′ = az and on every chart overlap | no target limit supplied | green-actual-coordinate-covariance |
| Canonical supported degree | `actualCanonicalSupportedPointCore_native` (`…CanonicalSupportedNativeComparison.lean:48`); `actualCanonicalSupportedArithmeticDeterminantDegree` (`…CanonicalSupportedArithmeticDegree.lean:35`) | the "canonical" tensor core equals the native core, so the degree identity also holds with canonical Gram | see note below | 14 standard-only reports |

**Note on the "canonical" tensor core.** It is the tensor of an ω factor (from `omegaAdjKaehlerIso` at `FaltingsRRActualGlobalIso.lean:28`, scaled by exp of the Green regular part) and an inverse-Cartier factor. The other-support Green product enters as an explicit weight argument, but it is the genuine Green product, not a free constant. The core is built in a chart D derived from the same (k, V) (`supportAdjunctionChart_spec`). Codex's own docstring (`…GlobalCartierFactorTensorPointMetric.lean`, at `actualFactorTensorPointCore`) says tensor-section product and frame invariance are still "next acceptance checks". No hypothesis assumes an isometry or the conclusion. "Canonical" here means "same chart", backed by the separate chart-independence results.

**Horizontal insertion pieces.** `verification/faltings-compatible-insertion-cohomology-scalar-20261030` is a sources-only snapshot under `source/`, built from adapted copies of our `FaltingsImageInsertionDensity`, `FaltingsOriginalInsertionContraction` and `FaltingsRRActualCompatibleExtension*` files. Its own README says the original C/E/N specialization is excluded. It is not an accepted increment.

## 2. Mapping onto our remaining items

**(a) Finite duality and the c′ facts (F): solved by Codex.**
- Codex's c′ is exactly our design's c′ (`FRR_DIRECT_ADJUNCTION_DESIGN.md` L4/L5).
- It finishes our "hard half": the Tate repair, the complete-intersection theorem, and four new modules (BaseChange, FibrePresentation, Uniformizer, CompleteIntersection). It also covers L3b (localization and cover descent: ResidueDiagonalContent, CoverDescent, ArithmeticSpan) and L3c (the J coefficient formula).
- Remaining gap, a bookkeeping adapter of roughly 100 lines (estimate):
  - Our DB is `originalSupportedUnitDetData` on HR(E, unit_E) (`RequestProject/Faltings/OriginalSupportedUnitH0.lean:73`). Codex's DB′ is on the pullback-unit carrier.
  - Codex already relates the two: `actualHorizontalSupportedUnitDetScalar_product` (`…ResidueSupportedUnit.lean:107`) to `actualHorizontalUnitH0DetData` (`…NativeDetCoordinates.lean:151`).
  - That last one has the same body as ours (`acyclicDeterminantData` = `ofBasis (canBasis …).reindex (Fintype.equivFin _)`), so it is probably `rfl` (conjecture).

**(b) Archimedean (A), residue metric and F1: partly solved.**
- (A) for c′ is proved in Codex's native metric.
- Matching our identity ‖σc‖·V⁻² = QW·QB needs:
  - QB = \|det U\|, after the basis adapter above.
  - QW = √det G_W. This needs our endpoint's ω(E)\|_E metric to equal Codex's core.
  - V⁻² = ∏_a OtherG(a). Our V (`rr/FaltingsRRActualUnitOrderedGreenFactor.lean:37`) is ∏_{i<j} G⁻¹, so this needs symmetry of `complexFibreMultiplicativeGreen`. I found no such lemma under that name; only `M5GreenConstruction.green_symm` exists, for a possibly different G. Open.
- Our `rr/FaltingsRRResidueMetric.lean` (chosen complex chart, Φ⁻¹(dz) coordinate, divided by exp(`originalGreenCanonicalResidueLog`)) and Codex's `actualOriginalOmegaPointCore` (`…OriginalOmegaPointMetric.lean:71`) have the same weight formula, \|coord\|·exp(Re regular part). But they use different coordinate maps: our refined-adjunction chart versus `omegaAdjKaehlerIso` plus `cotangentFrame`. They also live on different carriers: complexLine(omegaAdj) at p, versus the E-pullback of arithmeticSerreTarget at the divisor point. No bridge exists on either branch. That bridge is the real remaining F1 for our endpoint.
- Codex's `omegaAdjKaehlerIso` largely discharges our L6b risk (chart independence of the complex adjunction map), if we adopt its metric.

**(c) `actualRRHorizontalConstant_canonical_intersection` (`rr/FaltingsRRHorizontalCanonicalRestrictionIntersection.lean:173`): core identity done by Codex, not wired.** Expanding our 2·b_E + deg(SI) = 0 gives exactly log NB + log NW + Σ mult·(log QB + log QW) = −2·Σ mult·log V, which is Codex's 7d6 identity once the identifications in (a) and (b) are made. Our file still carries `omega_rel`, `eOmega`, `hcanonical` and the `sorry` at `FaltingsRRActualCanonicalResidueDeterminant.lean:108`. Codex names our `…_canonical_restriction` (`FaltingsRRHorizontalAdjunctionProductFormula.lean:72`) only in docstrings and never defines `actualRRHorizontalConstant`.

**(d) Endpoint in line-bundle form: not touched.** Codex has no `FaltingsRRActualFinalAssembly03`.

**(e) hConnected: not touched.** Every Codex Archimedean theorem takes it as a premise.

**Where our new modules duplicate Codex:**
- `FaltingsRRResidueDuality{Delta,Socle,Fibre,Koszul,Idempotent,Lattice}` are byte-identical on both branches.
- Our `Tate` is superseded by Codex's compiled version.
- `ResidueCanonicalNorm` 02–08 (complex adjunction-chart independence) overlap in purpose with Codex's Green covariance plus arithmetic-chart independence, but they cover a different chart family. They are not redundant only if we keep our metric.
- `ResidueMetric` parallels Codex's omega point metric; there are no shared declarations.

## 3. Definition consistency

- **Shared definitions are the same:** `omegaAdj`, `arithmeticSerreTarget`, `curveAcyclicQuotientData`, `complexFibreMultiplicativeGreen`, `complexFibreLogRegularPart` and `GeometricFibreWeightedHermitian` are identical on both branches. Codex modified only `lakefile.toml` among pre-existing files.
- **omegaAdj duplicate:** Codex still has `omegaAdj` defined twice in the same namespace (`ArithmeticDeterminantLines.lean:55` and `OriginalRelativeAdjunctionLineCore.lean:64`). We deduplicated it in 2dcb7fc9d. The bodies are identical, so this is compatible.
- **DW:** definitionally the same on both sides (`actualHorizontalResidueLine` is `arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier`, matching our `originalAdjunctionDualQuotientDet` in `rr/FaltingsRRActualAdjunctionDeterminant.lean:37`).
- **DB:** different carriers, as described in 2(a).
- **Points:** Codex's `ResidueSupportGeometry.primeHorizontalOriginalPoint` (`…ResidueSupportPoints.lean:283`, private) is a textual copy of our `primeHorizontalOriginalPoint` (`rr/FaltingsPrimeHorizontalOriginalPoints.lean:109`). It is a distinct constant, so a bridging lemma is needed (probably `rfl`, conjecture). The support index is MaximalSpectrum(ℂ⊗L) on both sides.
- **Point fibres:** different carriers, as described in 2(b).
- **Green norms:** the same G on both sides, with opposite conventions (our V is a product of G⁻¹; Codex multiplies by OtherG).

## 4. What blocks porting Codex onto our branch

1. **Missing and changed files.** Of the 675 sources in the canonical-supported-degree closure, 178 are absent on our branch (165 Codex `rr/` files and 13 others) and 18 differ. The differences are our dedup and module-format commits, for example `TwistGeneration/CoordinateBasicOpen` and `SheafCohomology/*`.
2. **Private-name prefix.** Codex's `rr.`-prefixed private-name references (the `weight%`, `pointNorm%` and similar macros) must be rewritten for our module names.
3. **Duplicate names.** Codex's `…Global*FrameAPI.lean` files redeclare 24 shared names in the same namespaces, so they will clash with our RequestProject modules if imported together. Examples: `ArithCoh.SerreLambda.serreChartCoordinates` (ours in `SerreLambda/SerreTargetFrames.lean`), `ArithCoh.Mumford.ExternalTensorOpenIso.pullbackCoordinates`, `ArithCoh.Curves.ModuleTrivialOn.restrict`.
4. **Heartbeat budget.** Our library builds at 8M heartbeats; Codex's results were checked at default limits, so that difference should not hurt.