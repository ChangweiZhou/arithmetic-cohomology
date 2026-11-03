# Archimedean half (A) of the horizontal adjunction: plan (read-only survey, 2026-10-30)

Method: `git show`/`git grep` on HEAD (a349b3e14), `origin/codex/faltings-branch` (339be6407),
`origin/jorgenson/branch` (64ad23dcc), `origin/codex/drr-branch` (d8bde1b3f) and the other remotes.
Nothing was compiled. "Built" means the `.olean` is newer than the source. Scripts and lists are in
`/tmp/claude-0/-home-user/439dba46-ea27-5371-8799-7c0ca3c27f90/scratchpad/arch/`: `clos2.py` (import
closure, following HEAD's version of a file when HEAD has it), `decls.py` (full-name scan),
`port_csd.txt` (files to port) and `clash.txt` (name clashes).

## 0. Target (Option B, coordinator 2026-10-30)

(F) is done: `rr/FaltingsRRHorizontalSupportedTraceAdapter.lean` is built and has no sorry.
- `c′ := originalSupportedResidueTraceScalar C E k V hV hj ha`, built from the basis of OUR DB.
- hfinite := `originalSupportedResidueTraceScalar_logNormProduct`.

In the product formula, the open input becomes:

    hmetric' (w) : ‖w.embedding c′‖ * (V w)⁻¹ ^ 2 = QW w * QB w

- QB = `actualRRRestrictionUnitFrameNorm C₀ E w.embedding` (unchanged).
- V = `actualRRUnitOrderedGreenFactor … (primeHorizontalOrderedPoints C₀ E w.embedding)` (unchanged).
- QW = the new line-bundle frame norm of the DW basis (section 4, N5).

`omega_rel`, `eOmega`, `hcanonical` and `FaltingsRRActualCanonicalResidueDeterminant` (3 sorries)
leave the build path.

## 1. Answers to the coordinator's (a), (b), (c)

**(a) Exact relation c′ = ε · c′_Codex · d⁻¹, with ε = ±1.**
- `actualHorizontalSupportedUnitH0GenericEquiv` is *defined* as `baseChangeEquiv ≫ actualHorizontalUnitH0GenericEquiv`
  (`FaltingsRRActualResidueSupportedUnit.lean:62`). So Codex's L-basis is r′ = r ∘ M, where r is our L-basis and
  M is the change-of-basis matrix from DB′ to DB. Then d = `actualHorizontalSupportedUnitDetScalar` = det M, up to the
  `c.reindex (c.indexEquiv …)` permutation.
- The dual bases satisfy r^∨ = r′^∨ · Mᵀ. Hence det_{r′^∨}(T s) = det M · det_{r^∨}(T s), by
  `determinantScalar_mul_det` (`RequestProject/SerreLambda/IntegralDeterminantLineMaps.lean:40`).
- The residue bases s = sw.reindex(sw.indexEquiv r) and s′ = sw.reindex(sw.indexEquiv r′) differ by a permutation.
  The same holds for the reindex inside d. So equality holds only up to a sign ε = ±1. All norms agree.
- Size: about 100–150 lines.
- **Not needed for (A); see (b).**

**(b) Codex's archimedean result transfers. A direct proof in our basis is shorter.**
- `actualHorizontalTraceScalar_embedding_factorization` (Codex `rr/FaltingsRRActualResidueTraceEmbedding.lean:58`)
  holds for *arbitrary* bases r, s of L.
- So Codex's 60-line proof `actualHorizontalSupportedResidueTraceScalar_actual_point_factorization`
  (`…ResidueNativePointTrace.lean`) can be copied with r := (our DB basis).map `actualHorizontalUnitH0GenericEquiv`.
  The copy is the same recipe as c′ in the adapter. It gives:

      σ c′ = det(e a ↦ τ_{e a}(r j)) · det(actualHorizontalResidueH0PointGenericLinear … (e a) (bw (idx.symm j)))

- Codex's `actualHorizontalResidueNativePointGram_volume` holds for arbitrary e and v. It gives
  √det G_native = ‖det N‖ · ∏_a OtherG(e a).
- Two of our own lemmas finish the job:
  - QB = ‖det U_ours‖ (unit readback, N3);
  - ∏_a OtherG(e a) = V⁻² (Green symmetry, N4).
- So hmetric' follows with no reference to d.
- Via d it also works: |det U_{b′}| = |σ d| · |det U_ours|, and the |σ d| factors cancel. That route needs (a) plus a
  matrix lemma, so it is longer.

**(c) Chart choice.**
- `actualHorizontalResidue_exists_nonzeroJacobianChart C E z` (HEAD `rr/FaltingsRRActualResidueJacobianAtlas.lean:16`,
  built) gives k, f, hz, hV, hj, ha for any point z of E.D. Then V = basicOpen f, and `Nonempty` comes from ⟨z, hz⟩.
- Take z from `Nonempty E.D`, which follows from `IsIntegral E.D` (the local instance from `actualRRPrimeClosure_isIntegral`).
- J ≠ 0 is not needed as an extra field. Codex's `actualHorizontalResidueJacobian_point_ne_zero` and
  `actualHorizontalRationalResidueJacobian_ne_zero` are unconditional in (k, V, hV, hj, ha).
- QW depends on the chart through the native/canonical core, so the chart must be one fixed `Classical.choose`
  per E (new structure, N1). It cannot be an `obtain` inside the proof.
- Chart independence of the value is optional. Codex's `actualHorizontalResiduePointGreenCore_norm_independent`
  (`…ResiduePointMetricIndependence.lean:39`, 63 lines, not in HEAD) is the donor if it is wanted.

## 2. Option 1 vs Option 2

### Option 1: adopt Codex's native residue metric (RECOMMENDED)

The endpoint ω-metric is Codex's formula at every complex point p:

    ‖v‖_p = ‖actualCotangentPointCoordinate_p (omegaAdjKaehlerIso v)‖ · exp(Re g_reg,p(p))

- `actualOriginalOmegaPointCore` (`…OriginalOmegaPointMetric.lean:71`) depends on E and i only through p, so it
  generalizes to all p by rfl.
- The cotangent chart and the Green pole chart are the same chart:
  - `actualOriginalGreenCoefficient_cotangent` (`…GreenCotangentCoefficient.lean:36`);
  - `actualSupportedOriginalGreenCoefficient` (`…SupportedOriginalGreenCoefficient.lean`).
  So this is the intrinsic residue metric, and no chart-independence theorem is on the path.

Declarations needed (all on `origin/codex/faltings-branch`, **none in HEAD**). Hypotheses are
C : LCIProjectiveFlatRelativeCurve K, E with [IsIntegral E.D], hSmooth, P, A, hConnected, and the chart (k, V, hV, hj, ha) with
`[Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]`. No isometry, metric, Jacobian or comparison premise appears:

| declaration (file:line) | statement |
|---|---|
| `omegaAdjKaehlerIso C σ hSmooth` (`rr/FaltingsRRActualGlobalIso.lean:28`, copy of jorgenson `OmegaAdjKaehler/GlobalIso.lean:28`) | `complexLine C₀ σ (omegaAdj C) ≅ (complexFibreMap C₀ σ).kaehler` |
| `actualOriginalOmegaPointCore` / `_norm` (`…OriginalOmegaPointMetric.lean:71,81`) | the formula above |
| `actualHorizontalResiduePointGreenCore` / `_norm` (`…ResiduePointGreenCore.lean:75,88`) | native core: ‖v‖ = ‖coord v / J(p_i)‖ · OtherG(i), with OtherG(i) = ∏_{j≠i} G(p_j, p_i) |
| `actualHorizontalResidueNativePointGram_volume` (`…ResidueNativePointGram.lean:173`) | for all e, v: √(det G_native e v).re = ‖det N(e,v)‖ · ∏_a OtherG(e a) |
| `actualHorizontalSupportedResidueTraceScalar_native_gram_volume` (`:188`) | ∃ e, ‖det U_{b′}‖ · √det G = ‖σ c′_C‖ · ∏_a OtherG(e a) (on DB′) |
| `actualHorizontalNativeResidueArithmeticDeterminantDegree` (`…ResidueNativeArithmeticDegree.lean:39`) | the all-place sum of the above, plus (F) on DB′; a `def … := by … exact` with an inferred type |
| `actualCanonicalSupportedPointCore` / `_native` (`…CanonicalSupportedPointCore.lean`, `…NativeComparison.lean:48`) | the canonical tensor core (cF ⊗ cG on the produced charts) **equals** the native core |
| `actualCartierTensorPointNormProduct` (`…GlobalCartierTensorPointNormProduct.lean:339`) | ‖s⊗t‖_tensor = ‖s‖_cF · ‖t‖_cG, where cF is the ω core through `omegaAdjKaehlerIso` and cG is the inverse-Cartier core with weight exp(ρ)/‖δ‖ · OtherG |
| `actualCanonicalSupportedArithmeticDeterminantDegree` (`…CanonicalSupportedArithmeticDegree.lean:35`) | the degree identity with the canonical Gram (inferred type) |

**Hypotheses we cannot discharge: none.**
- hConnected is discharged by `complexRationalPoint_preconnected C σ hSmooth hGI` (HEAD, built).
- The chart comes from (c).

Every Codex result is sorry-free per its receipts (re-run `#print axioms` after the port).

### Option 2: bridge our chosen-chart metric (`rr/FaltingsRRResidueMetric.lean`)

- The weights are identical. Ours is exp(`originalGreenCanonicalResidueLog`) = exp(−Re g_reg,p(p)), and the norm is
  coord/weight. Codex's is `originalOmegaGreenLogCoefficient`, the same term.
- Only the coordinate differs. Ours is the refined-adjunction functional Φ⁻¹(dz) ↦ 1. Codex's is
  `omegaAdjKaehlerIso` followed by d(globalChart_p).
- The bridge must prove `actualRRResidueCanonicalCoordinate p = actualOmegaPointCoordinate p`, at least in modulus. That needs:
  - (i) the principal-chart dz equals d(complexFibreGlobalChartAt p) at p (probably short);
  - (ii) our `ActualRRResidueChart` adjunction map equals Jorgenson's normalized `AdjunctionChart` frame.
    This is the L6b cross-family adjunction-chart independence: 1–3k lines, the main risk in FRR_PLAN_AFTER_REVIEW.
    No donor exists on any branch. `ResidueCanonicalNorm02–08` cover only our own chart family.
- Option 2 **still needs the same Codex port** (omega closure + canonical closure), because the residue/Jacobian
  calibration of the ω ⊗ O(E) tensor metric exists only relative to `omegaAdjKaehlerIso`.
- So Option 2 = Option 1 + 1–3k lines of risky work. **Rejected.** `FaltingsRRResidueMetric` and
  `ResidueCanonicalNorm02–08` leave the critical path.

## 3. Green symmetry: already proved in HEAD

- `ArithCoh.Archimedean.complexFibreMultiplicativeGreen_reciprocity (p q) : G p q = G q p`
  (`RequestProject/Archimedean/ComplexFibreGreenReciprocity.lean:225`). It holds including the diagonal, for every
  smooth positive area A, with hConnected explicit.
  - The proof is genuine: the Green identity with cutoffs.
  - Built (.olean 10-26); audit file `RequestProject/Verification/ComplexFibreGreenReciprocityAudit.lean`.
- It is already consumed. `actualRRResidueOtherGreenProduct_eq_unitFactor (ss) (hs : ss.Nodup) :
  ∏_{q∈ss} ∏_{r∈ss, r≠q} G r q = (actualRRUnitOrderedGreenFactor ss)⁻¹ ^ 2`
  (`rr/FaltingsRRActualCanonicalResidueGreenProduct.lean:83`, built, in roots, no sorry). This is exactly V⁻² = ∏_i OtherG(i).
- Other branches:
  - jorgenson, drr and mumford have only `RequestProject/Faltings/GreenSymmetry.lean`, which is finite-graph Green
    reciprocity and irrelevant.
  - `M5GreenConstruction.green_symm` is for a supplied spectral kernel, a different G.
  - Wentworth and Aristotle have DtN-form symmetries, also irrelevant.
- **Nothing new to prove** beyond a reindexing lemma (N4).

## 4. Recommended route: step list

### Phase A1: hmetric' with the native core (smallest closure)

Port the 15 files absent from HEAD in the closure of `FaltingsRRActualResidueNativeArithmeticDegree`, following HEAD's
versions of shared files. They total 2,538 lines, with **0 name clashes** and **0** `rr.`-prefixed private names:

- `ResidueSupportPoints` (476)
- `ResiduePointSectionEvaluation` (298)
- `ResidueRawFrame` (272)
- `ResidueNativePointGram` (216)
- `ResidueSupportFramePoint` (160)
- `ResiduePointCoefficient` (150)
- `ResidueNativePointTrace` (138)
- `ResiduePointScalarEvaluation` (133)
- `ResidueTraceEmbedding` (125)
- `ResiduePointMetricIsometry` (117)
- `ResiduePointGreenCore` (114)
- `ResidueNativeArithmeticDegree` (108)
- `ResidueNativePointEvaluation` (107)
- `ResidueNativeFiniteLog` (85)
- `ResidueSupportDistinct` (39)

All are `rr/FaltingsRRActual…`. Add them to the `FaltingsRR` roots and record each in FRR_COORDINATION.md §6.
The DRR `*Core` files that Codex's `ResidueH0Lattice` imports are not needed, because HEAD's ResidueH0Lattice was already rewired.

New files:

| # | file | content | size |
|---|---|---|---|
| N1 | `rr/FaltingsRRHorizontalResidueChartChoice.lean` | `structure FRRResidueChart C E` with fields k, V, hV, hj, ha, z, hz; `frrResidueChart C E := Classical.choice` from `actualHorizontalResidue_exists_nonzeroJacobianChart`; `instance : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)`; `c′ := originalSupportedResidueTraceScalar` at this chart | 40–60 |
| N2 | `rr/FaltingsRRHorizontalTraceScalarArchimedean.lean` | `originalSupportedResidueTraceScalar_actual_point_factorization` (Codex's proof with our r), then `…_native_gram_volume`: ∃ e, ‖det U_ours e‖ · √(det G_native e v).re = ‖σ c′‖ · ∏_a OtherG(e a) | 120–180 |
| N3 | `rr/FaltingsRRHorizontalUnitPointReadback.lean` | (i) `actualHorizontalResidueSupportPoint C E σ i = primeHorizontalOriginalPoint C₀ E σ i`, on the same index MaximalSpectrum(ℂ⊗L). Codex's is a private textual copy, so reach it with a `mkPrivateNameCore` macro; probably rfl (conjecture). (ii) entries of `actualRRRestrictionUnitMetricMatrix` = τ_j(r k). (iii) `actualRRRestrictionUnitFrameNorm C₀ E σ = ‖det U_ours e‖` for every e (row permutation, `Matrix.det_permute`; start from `actualRRRestrictionUnitFrameNorm_eq_det`, `FaltingsRRActualRestrictionDegree.lean:392`) | 150–300 |
| N4 | `rr/FaltingsRRHorizontalResidueGreenSymmetry.lean` | ∏_{i : SupportIndex} OtherG(i) = (V)⁻¹^2, and ∏_a OtherG(e a) = ∏_i OtherG(i), from `actualRRResidueOtherGreenProduct_eq_unitFactor` + `List.ofFn`/`Fintype.prod_equiv` + N3(i) + `primeHorizontalOrderedPoints_nodup` | 60–120 |
| N5 | `rr/FaltingsRRHorizontalResidueFrameNorm.lean` | `QW w := √(det Gram).re` with Gram j l = Σ_{i : SupportIndex} ⟨v_j(i), v_l(i)⟩ in the point core, v_j = `actualHorizontalResidueH0PointGenericVector … (1 ⊗ bw j)` (this is the genuine H0 section at p_i, by `_native`); this Gram is e-free; `QW = √det G_native e v` for all e; `QW_pos`; **theorem `actualRRHorizontalResidue_metric : ‖w.embedding c′‖ * (V w)⁻¹ ^ 2 = QW w * QB w`** | 100–150 |
| N6 | edit `rr/FaltingsRRHorizontalAdjunctionProductFormula.lean` | c := c′; hfinite := adapter `_logNormProduct`; hmetric := N5; drop `omega_rel`, `eOmega`, `hcanonical` and the imports of `CanonicalResidueDeterminant`/`CanonicalPresentationGlobal`; redefine `actualRRCanonicalResidueRestrictionLine` with the new QW. The linear-arithmetic proof body is unchanged | ±80 |

Phase A1 totals: 15 ported files (about 2.5k lines) and about 0.55–0.9k new lines.

### Phase A2: make QW the endpoint's tensor metric (needed for honesty, not for hmetric')

N5 with the *native* core gives a true hmetric'. But that core is defined by the expected formula ‖coord/J‖·OtherG.
For the line-bundle endpoint, QW must be the Gram in the metric ω̂ ⊗ Ô(E) restricted to E.

Port the rest of the closure of `FaltingsRRActualCanonicalSupportedArithmeticDegree`: 95 more files, about 9.5k
lines (110 files and 12.0k lines in all, list in `port_csd.txt`). This includes the Jorgenson OmegaAdjKaehler packet,
taken **only** as Codex's `rr/FaltingsRRActualGlobal*` copies plus Codex's
`RequestProject/Jorgenson/OmegaAdjKaehler/{AffineSections,AffineTensor,Derivations}.lean`. HEAD has only `JacobianDerivation.lean`.

Mechanical fixes:
- Rewrite 56 `mkPrivateNameCore \`rr.…` uses in 15 files to our module names (Tier-B precedent).
- Remove the 24 clashing declarations (section 5).

New file:

| # | file | content | size |
|---|---|---|---|
| N7 | `rr/FaltingsRRResidueOmegaMetric.lean` | `frrOmegaResidueCore C σ hSmooth P A hConnected p` for every point p (the endpoint ω-metric); `actualOriginalOmegaPointCore … i = frrOmegaResidueCore (supportPoint i)` (rfl) and its refinement form, via `actualOriginalOmegaPointCore_refinement`; `QW` (N5) = Gram in `actualCanonicalSupportedPointCore`, via `actualCanonicalSupportedNativeGram_native`; explicitly typed restatements of Codex's `def … := by exact h` endpoints (coordination rule 4) | 120–200 |

### Phase A3 (intersection side, outside (A), listed so it is not forgotten)

The rewired `actualRRCanonicalResidueRestrictionLine_degree_intersection` needs:
- (B2) Our O(E) Green datum at support points equals Codex's cG: the dual of
  `actualRRHorizontalSupportPointGreenDatum` (`FaltingsRRActualFiniteSignedPointGreenNorm.lean`) against
  `CanonicalCartierTensor.canonicalInversePointCore` with H = exp ρ / ‖δ‖ · OtherG.
  - Both weights are `complexFibreCartierGreenNormCoefficient` · OtherG. `_pole` (HEAD
    `ComplexFibreCartierGreenWeight.lean:116`) turns both into exp(−reg)/|t′(p)|.
  - What remains is comparing the two local equations t, t′ of E_σ at p_i (t′ = u·t). Codex's
    `FaltingsRRActualCartierGreenMetricCovariance.lean` (125 lines) is a donor.
  - Size: 300–700 lines.
- Carrier transport: our `PB.obj SI` point fibre at q against Codex's E-then-point carrier
  (`actualSupportedResiduePointIso`, `…GlobalNativeCartierTensorPointMetric.lean:183`). Then the tensor degree
  split, via `actualRRDatumRestrictionDegree_tensor` and Codex's `actualCartierTensorPointNormProduct`.
  Size: 0.5–1.5k lines.

## 5. Duplicate-name clashes

Full names are scanned against all HEAD `.lean` files, and closure membership against the HEAD closure of
{AdjunctionProductFormula, Horizontal/VerticalQuadraticHead, HeadInsertionDirect, SupportedTraceAdapter}.

- **Phase A1 (native closure): 0 clashes.**
- **Phase A2 (canonical closure): 24 full names in 5 Codex "narrow API" files.**
  - **Live clashes**, where the HEAD owner is already in our closure:
    - `ArithCoh.SerreLambda.{serreChartCoordinates, _transition, serreTargetAmbientFrame, _transition,
      serreChartRestrictIso_generator, serrePullbackSection, _res, _smul,
      serrePullbackLineCoordinates_generator_typed, serrePullbackLocalFrame_unit}` (10 names). HEAD owners:
      `SerreLambda/SerreTargetFrames{,Omega,Normalization}.lean`.
    - `ArithCoh.Curves.ModuleTrivialOn.restrict`. HEAD owner: `ClosedImmersion/LineBundleCoherenceCore.lean`.
  - **Latent clashes**, where the HEAD owner is not yet in our closure (and not in FinalAssembly03's):
    `ArithCoh.Mumford.ExternalTensor{OpenIso,Sections,Balanced}.*` (13 names, `pullbackCoordinates`,
    `restrictionFrame`, `pulledSection`, `normalizedTensorCoordinates`, …).
  - Codex files involved:
    - `FaltingsRRActualGlobalPullbackFrameAPI`;
    - `GlobalOmegaFrameAPI`;
    - `GlobalTensorFrameAPI`;
    - `GlobalOriginalFrameUnitAPI`;
    - `GlobalOmegaTransition` (`serreTargetAmbientFrame_transition`).
  - Fix (coordination rule 1): replace each redeclaration with an `import` of the HEAD owner, deleting the
    `abbrev`/`def`. Codex's are `abbrev`s to private copies, so this is valid only where the bodies agree
    (check each one by diff). Otherwise rename into `ArithCoh.Faltings.<Topic>`.
  - The port list has no internal duplicates.
  - Never also import the jorgenson originals `RequestProject/Jorgenson/OmegaAdjKaehler/*` (Problem 2:
    `omegaAdjKaehlerIso` etc. would clash).
- **Option 2** would add the same 24 (it needs the same port) and no further ones. Our `ResidueCanonicalNorm`
  namespace shares no names with Codex.

## 6. Order of work and risk

1. **A1 port first.** 15 files with no clashes. Build them with `lake build` on each new root. This is the
   lowest-risk step and makes hmetric' sorry-free.
2. N1 → N3 → N4 → N2 → N5 → N6. Main risk: N3(i), the bridge from Codex's private copy of
   `primeHorizontalOriginalPoint`. If it is not rfl, prove equality of the two `ofFn`/`Spec.map` bodies (≤100 lines).
3. A2 port plus the clash surgery, then N7.
4. A3 (B2 + carrier) together with the line-bundle rewiring of `CanonicalRestrictionIntersection`.

After step 2, `FaltingsRRActualCanonicalResidueDeterminant` and its sorries are off the path. So are the divisor-form
residue group (`…CanonicalGreenResidueVector`, `…ResiduePointNorm`, `…ResidueFrame`, `…ResidueRepresentative`,
`…ResidueEvaluation`, `…ResiduePairingMatrix`), `FaltingsRRResidueMetric` and `ResidueCanonicalNorm*`.
