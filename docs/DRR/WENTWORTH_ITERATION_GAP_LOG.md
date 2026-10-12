# Wentworth — permanent iteration-by-iteration remaining-gap log

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Working branch:** `codex/wentworth-branch`  
**Last refreshed:** 2026-10-12 (America/New_York), third G1C iteration: neck open embedding and original global charted-space  
**Primary objective:** formalize original Wentworth bosonization normalization from actual global Riemann surfaces, not merely the reverse conditional recurrence.

## Update convention for EVERY iteration

1. Read the CURRENT branch head and inspect related existing modules before producing more source.
2. Append a dated iteration entry HERE, with concrete module names/commits, exact mathematical consequences and outstanding assumptions; simultaneously refresh the detailed `WENTWORTH_BISECTION_GAP_REGISTER_2026-10-12.md`.
3. Give every gap one of **source-candidate**, **partially addressed**, **mathematically open**, or **kernel-verified**. `source-candidate` explicitly does NOT mean elaborated Lean.
4. Bisection must identify the first original-geometric theorem not produced. Do not promote a conditional theorem, an externally supplied family/metric, or a bare determinant number into a completed genuine geometric proof.
5. Never equate a local cut-and-sewn quotient with a proper holomorphic smoothing family without an actual complex analytic atlas and t-dependence.
6. Per current user instruction, no Lean compilation/CI/new branch. Reuse prior producers and commit on the EXISTING branch.

## Current remaining-gap table — latest iteration 2026-10-12, G1C-2 neck open embedding and charted space

| ID | Substantive target | Current status | Exact next unsolved junction |
|---|---|---|---|
| G1A | Original one-cap real/complex exterior DtN on maximal H¹; exact two-circle physical normal and rank-one correction | **Source-candidate** | Kernel acceptance/axiom provenance remains untested at user's no-build instruction; full complex harmonic PDE converse is not asserted |
| G1B | True angular sewing on Haar L², two-cap scaled DtN, zero/length accounting, rank-one correction and small-mass constant kernel | **Source-candidate** | Identify these with actual cut-surface physical harmonic boundary operators in a global analytic smoothing |
| G1C-1 | Two fixed original compact curves/charts, genuine disk cuts for small nonzero t, no-collapse quotient, scalar descent, compact/Hausdorff fibres | **Source-candidate; underlying fixed-t geometry assembled** | Kernel acceptance untested; proper analytic total-family construction remains G1C-3 |
| G1C-2 | Genuine fixed-t sewn complex-curve neck and full topological atlas | **Source-candidate open neck embedding, true OpenPartialHomeomorph, lifted unchanged core charts and global ChartedSpace; NOT IsManifold** | **FIRST MATHEMATICAL LEAF:** prove every selected sewn chart transition analytically compatible, then build genuine complex IsManifold |
| G1C-3 | Proper holomorphic t-family and stable central node | **Partially addressed: original fixed curves, t-indexed compact fibres and one joint open holomorphic (t,z) neck** | Give the full dependent total space a jointly compatible complex analytic topology and proper holomorphic projection; construct/study t=0 nodal fibre |
| G1C-4 | Actual Dirichlet solutions and physical Neumann jump on cut X_t with conformal/Arakelov metric | **Mathematically open** | Global harmonic PDE trace/normal equivalence, matched H¹ graph core, physical outward normals/conformal factor and seam arclength; identify with two-cap sewn normal, not by definition |
| G2 | Primed actual jump determinant and normalized limit 1/2 | **Mathematically open** | Schatten-1 or relative-zeta determinant framework for the ORIGINAL physical jump, convergence from the actual rank-one presentation and special-value normalization |
| G3 | Original BFK gluing and shrinking disk zeta normalization | **Mathematically open** | Prove geometry-level BFK formula on the constructed actual family with right disk, length and zero-mode factors |
| G4 | Fay/period/canonical Arakelov metric and precise Polyakov–Alvarez anomaly | **Mathematically open** | Original A-normalized differentials, period-matrix degeneration, canonical densities and (5.4)–(5.8) on the SAME global X_t |
| G5 | Faltings delta degeneration, genus-one anchor and original bosonization coefficient | **Mathematically open** | Discharge original global geometric inputs, currently conditional in reverse assembly, with one consistent metric normalization |

## Iteration 2026-10-12 — G1C: fixed original compact-curve family and topological sewing

### Result produced and committed (source-only)

This iteration constructs the **set-level compact cut-and-sewn fibres from a single fixed pair of original projective smooth arithmetic-curve complex fibres**, rather than choosing unrelated exterior caps at each t.

For two fixed original chart disks of radius exp(a0) and each actual complex parameter
`0 < ||t|| < exp(2 a0)`, set
`r(t)=sqrt(||t||)` and `a(t)=log(r(t))`.
The original curves, marked charts, area densities, partitions and outer cutoffs remain fixed; only their removed coordinate open disks shrink. The actual cut surfaces are the complements of those disks.

**New source files:**

1. `WentworthPlumbingOriginalCutCaps.lean` — defines cut sets on actual original complex points; proves the complement-of-original-open-disk criterion; constructs inverse-chart points on the actual physical seam.
2. `WentworthPlumbingOriginalGlobalCutQuotient.lean` — constructs the original two-curve `Quot` from their actual cut subspaces, generating only `z_+z_-=t` seam identifications; includes original quotient projections, exact coordinate product and final quotient topology.
3. `WentworthPlumbingOriginalGlobalScalarDescent.lean` — proves pointwise boundary compatibility is necessary/sufficient for unique scalar descent on the ACTUAL quotient and proves continuity from continuous original scalar pairs.
4. `WentworthPlumbingOriginalNeckChartDomain.lean` — defines the genuine common target of both original charts under `z_-=t/z_+`; constructs cut points on both neck halves, a piecewise map to the original global quotient and proves agreement at their balanced seam using the ORIGINAL complex polar formula.
5. `WentworthPlumbingOriginalSeamPairingUniqueness.lean` — proves reciprocal seam pairing is functional and bijective even with periodic real angle lifts, using actual marked original chart values.
6. `WentworthPlumbingOriginalGlobalNoncollapse.lean` — proves the primitive quotient's generated equivalence is **exactly equality or the genuine seam matching**; the two original cut inclusions are injective and cross-component identifications occur iff the points are genuine original matched seam endpoints.
7. `WentworthPlumbingOriginalFixedCurveRecut.lean` — canonically recuts ONE fixed original compact curve at any smaller radius, preserving its curve, holomorphic chart, metric area data and outer cutoff definitionally.
8. `WentworthPlumbingOriginalFixedCurveFamily.lean` — over the actual punctured complex t-disk constructs a nonempty parameterized family of original sewn point carriers from ONE fixed pair of original curves/charts; carries exact original seam equation and noncollapse to every t. This is an indexed set-level family, NOT a holomorphic family topology.
9. `WentworthPlumbingOriginalFixedFamilyDtN.lean` — attaches the PREVIOUSLY constructed two-cap closed DtN normal to the SAME fixed-original-curve t-dependent cut data. Derives `N_t^scaled=2|D|+Q_t`, original physical radius ratios `epsilon_±=sqrt(||t||)/exp(b_±)`, the rank-one operator bound and the explicit small-mass constant-kernel criterion.
10. `WentworthPlumbingOriginalGlobalCompactness.lean` — reuses already existing `ComplexFibreCompact` and `ComplexFibreHausdorff`, shows the actual deleted coordinate disk image is open, cut pieces are closed and compact, and their physical sewn quotient is compact by continuous surjection.
11. `WentworthPlumbingOriginalFixedFamilyCompactness.lean` — shows the complex admissible parameter set is open and every point carrier from the SAME original fixed-curve pair is compact and has no unintended point identification.

Additionally, two targeted source-level repairs were committed in `WentworthPlumbingTwoCapClosedDtN.lean` and `WentworthPlumbingOriginalGlobalCutQuotient.lean`, completing the explicit two-cap additive calculation and quotient-projection continuity step.

### What has and has NOT been established

The formalized objects refer to the project’s **genuine previously constructed complex rational points**, projective smooth original curves, and original open holomorphic coordinate charts. They do **not** replace them with a formal annulus or detached quotient of two abstract Fourier spaces. The gluing generator is literally the original balanced coordinate seam `z_+z_-=t`. No-collapse is established at source level before using the quotient as a geometric carrier. Original compactness is reused, rather than assumed.

**Do not call this an actual proper holomorphic smoothing family yet.** The t-indexed collection currently has a set-level `Sigma` total carrier and a compact final-topology quotient on each fibre. The TOTAL carrier does not have the required jointly varying complex analytic topology, holomorphic t-map, properness or smooth morphism. The pointwise neck coordinate map's continuity/injectivity, holomorphic atlas and quotient Hausdorffness are not proved. Nor are the physical `X_t` Dirichlet solutions, metric-specific normal comparisons, BFK gluing or zeta determinant.

**First mathematical gap for the NEXT iteration: G1C-2** — prove non-collapsing original neck chart is a continuous local homeomorphism onto an open subset of the compact quotient, prove Hausdorffness and holomorphic compatibility with each original marked curve chart. Then address G1C-3 genuine parameter-varying global analytic family and central nodal limit. Do not return to detached Fourier model estimates.

### Verification and branch facts

- All newly listed Lean modules are **UNCOMPILED source proof candidates** under the user's no-compilation instruction; this log claims no kernel verification or Lean certification.
- The mathematical bisection first moves the global *underlying point carrier* from absent to a concrete source implementation; it does not claim G1C as a whole is complete.
- No new Git branch, CI/Actions run, Lean build or axiom audit.
- Last math source commit in this iteration: `c65f39d9b2ba9dd1909e0c03c5830f93e690ca3c` (subsequent targeted source repairs are recorded in the final repository commit history).


## Iteration 2026-10-12 — G1C-2: actual Hausdorff quotient, embedded seam and jointly analytic neck

**Baseline branch head:** `28938a414c7e7a5eb7bcafa8e72a61510eab3eb8`  
**Latest mathematics commit before logging:** `962a1230039b2f9475c079543debb6b41e8e1664`  
**Status:** nine NEW SOURCE-LEVEL, UNCOMPILED Lean theorem candidates and three targeted source edits; all work stays in `codex/wentworth-branch`.

### Bisection: first previous unsolved junction

The predecessor had the genuine original fixed-curve cut quotient `X_t^cut` with exact `zw=t`, no-collapse and compactness, but no Hausdorffness or neck-chart topology. Split that mathematical gap into:

1. **G1C-2A (topological quotient):** closed physical equivalence relation and genuine Hausdorff quotient.
2. **G1C-2B (holomorphic neck chart):** open original two-chart overlap, continuous injective quotient parametrization, open image/continuous inverse, then full original complex atlas.
3. **G1C-3A (variation in t):** one joint `(t,z)` holomorphic collar on a fixed original curve pair; attach it to a jointly topologized total family.

### Concrete source work

1. `WentworthPlumbingOriginalNeckInjective.lean` — injectivity of `neckPoint` in all outer/outer, inner/inner, and mixed-side cases. The mixed case uses the PREVIOUS actual reciprocal-seam noncollapse and the strict physical radius contradiction, not a chart-embedding hypothesis.
2. `WentworthPlumbingOriginalClosedSeamGraph.lean` — the cross-cap original curve matching graph is the continuous image of the COMPACT COMPLEX sphere `|z|=sqrt(|t|)`. Using original marked chart inverse maps at `z` and `t/z`, it is compact and closed. Crucially, do not use real `arg` to parametrize a continuous compact sphere: its branch cut would invalidate that argument.
3. `WentworthPlumbingOriginalClosedEquivalence.lean` — the EXACT equivalence graph generated by original surface sewing is the union of the original preglued diagonal and the forward/reverse physical compact-circle images; it is closed.
4. `WentworthPlumbingOriginalGlobalHausdorff.lean` — constructs a compact-Hausdorff closed-equivalence quotient separation proof: the quotient projection is closed by compactness of the saturation of any original closed set; distinct compact equivalence classes admit disjoint original neighborhoods that descend to disjoint quotient opens. Applies it to the actual original sewn curve point quotient. No Hausdorffness is supplied as an independent premise.
5. `WentworthPlumbingOriginalNeckAnalyticOverlap.lean` — the original common `z` and `t/z` marked chart target intersection is OPEN and contains the genuine balanced circle. On it the original holomorphic reciprocal map has derivative `-t/z² != 0`.
6. `WentworthPlumbingOriginalExplicitNeckAnnulus.lean` — explicit open collar
   `|t|/exp(b_minus)<|z|<exp(b_plus)`, strictly straddling `|z|=sqrt(|t|)`, derived from the original two curves' EXISTING auxiliary marked chart cutoff radii rather than a free collar estimate.
7. `WentworthPlumbingOriginalNeckContinuous.lean` — uses ACTUAL quotient inclusion maps, continuity of each original holomorphic inverse chart on its closed half-neck, and equality on the genuine seam to prove continuity of the constructed `neckPoint` by closed-set pasting. Together with #1, it is a continuous injection from an OPEN actual complex domain.
8. `WentworthPlumbingOriginalEmbeddedSeam.lean` — using original complex-circle compactness, original geometric quotient Hausdorffness and injective original chart, proves the physical seam is a CLOSED EMBEDDED circle whose image is EXACTLY the intersection of the two original cut-curve images.
9. `WentworthPlumbingOriginalJointHolomorphicNeck.lean` — from ONE fixed original marked pair constructs the actual OPEN joint parameter-coordinate domain in `ℂ×ℂ`:
   `0<|t|<exp(2a0), |t|/exp(b_minus)<|z|<exp(b_plus)`.
   The real `z` never vanishes and the true reciprocal transition `(t,z)->t/z` is jointly complex differentiable. A parameter-preserving map into the previously constructed dependent family of original sewn cut points is defined.

**Three source-level edits in these new files** repair explicit orientation of the reciprocal radius equality, the compact sphere subtype witness, and the closed half-neck order cover. NO Lean/lake compilation, GitHub Actions or recursive axiom audit was performed.

### Updated mathematical remaining gaps (all statuses relative to SOURCE, not certified)

- **G1C-2A source-candidate closed:** compactness and Hausdorffness of each fixed-t original sewn quotient via the proved closed original seam equivalence. Still uncompiled.
- **G1C-2B partially addressed:** true neck overlap open; `neckPoint` continuous and injective; physical seam a closed embedded complex circle; actual nonzero holomorphic reciprocal Jacobian. **FIRST REMAINING MATHEMATICAL LEAF:** prove `neckPoint` is OPEN onto an open subset of the original quotient and has a continuous inverse, then attach all original plus/minus holomorphic chart transitions and the full Riemann-surface atlas. A continuous injection from an open subset of ℂ to a Hausdorff quotient is NOT automatically a homeomorphism.
- **G1C-3A partially addressed:** the ORIGINAL fixed-curve family has an explicit jointly open analytic `(t,z)` collar and holomorphic `t/z`. **OPEN:** topology and complex structure on the ENTIRE Sigma total-space carrier, continuity/holomorphy of the jointly varying neck-to-total map, compatibility with unchanged original core charts, properness and the stable nodal central fibre. Merely having compact Hausdorff individual point fibres does NOT prove the total family is holomorphic or proper.
- **G1C-4 mathematically OPEN:** metric-dependent physical global Dirichlet/Neumann jump comparison, matched trace/H¹ graph core and conformal boundary factors. The two-cap sewn DtN exists only as a SOURCE-level candidate.
- **G2 mathematically OPEN:** ACTUAL original physical primed jump zeta determinant, trace-ideal realization, determinant continuity and normalized `1/2` limit. Current rank-one nuclear presentation and algebraic model endpoint are NOT that theorem.
- **G3 mathematically OPEN:** actual BFK gluing and original Euclidean shrinking disk zeta normalization with zero modes.
- **G4 mathematically OPEN:** global normalized Fay periods, prime form, Arakelov density and Polyakov–Alvarez anomaly `(5.4)–(5.8)` on the SAME actual family.
- **G5 mathematically OPEN:** original Faltings/delta degeneration, genus-one normalizing input and bosonization recurrence without conditional geometric placeholders.

**Do not rework original Fourier rank-one series or treat the current topological cut quotient as a certified proper holomorphic family. Next mathematical target is the OPEN IMAGE/inverse of the already constructed original `neckPoint`, followed by the entire original atlas and joint parameter family.**

### Certification and repository policy

All nine new modules are SOURCE-ONLY proof candidates and MAY contain elaboration/tactic errors because compilation was forbidden. The absence of `sorry`/`admit` or the existence of commits does not establish a verified Lean theorem. No new branches, CI, builds, or unrelated repository merges were performed. The detailed cross-project bisection register is updated in parallel.


## Iteration 2026-10-12 — G1C-2 neck OPEN EMBEDDING and ORIGINAL global ChartedSpace

**Starting GitHub head:** `fb1be2f05956eaba7ed1119e63b70a12cede62ab`  
**Last mathematical source head before log refresh:** `036b1ddc0e29e09ce0a8e6bba2a3cc9012763d98`  
**Mode:** source-only, no compilation, CI, branch creation or unrelated merges. All new theorems are candidate Lean sources and not kernel-verified.

### Binary bisection at the previous first missing theorem

The preceding iteration left the genuine original `neckPoint` continuous and injective on an OPEN complex coordinate domain, but its IMAGE was not known to be open in the sewn quotient. The present proof attack split this precise gap into:

- **G1C-2B(i):** the actual original positive and negative cut-curve preimages of arbitrary open neck coordinate sets must be open and saturated under the ACTUAL seam relation;
- **G1C-2B(ii):** the quotient of those saturated original chart slices must be EXACTLY the image of `neckPoint`;
- **G1C-2B(iii):** derive actual open embedding and inverse chart, then attach unchanged original core charts and assemble a GLOBAL `ChartedSpace`, without equating that to an analytic manifold.

### Actual new source producers (12 files)

1. `WentworthPlumbingOriginalNeckOpenSaturation.lean`: constructs true plus/minus original cut-curve chart-open slices; shows genuine `z_+ z_- = t` seam membership is equivalent on the two representatives, proves saturation under the exact generated seam equivalence and proves their quotient images are OPEN in the original final quotient topology.
2. `WentworthPlumbingOriginalNeckImageEquivalence.lean`: identifies the quotient of those original saturated chart slices EXACTLY with the original already constructed `neckPoint` image. Positive source uses `z=originalChart_+(p)`; negative uses `z=t/originalChart_-(q)` and the actual reciprocal involution, with the physical inner/outer radius inequalities proved.
3. `WentworthPlumbingOriginalNeckOpenEmbedding.lean`: derives that `neckPoint` is an OPEN MAP from the ACTUAL complex neck subtype to the ACTUAL original cut-and-sewn quotient; combines the previous original continuous injection and open map into `IsOpenEmbedding` and obtains a genuine homeomorphism with continuous inverse on its OPEN image.
4. `WentworthPlumbingOriginalNeckOpenChart.lean`: constructs the actual Mathlib `OpenPartialHomeomorph CutGlued ℂ` by composing the inverse of the newly proved neck open embedding with the genuine open coordinate subtype inclusion; identifies its source with the actual `neckPoint` range.
5. `WentworthPlumbingOriginalOpenCoreNeckCover.lean`: shows each original closed cut point inclusion is a CLOSED EMBEDDING (original compact cut, Hausdorff quotient); proves the positive and negative surviving cores are OPEN, the two original cuts cover the quotient, their intersection is EXACTLY the embedded real physical seam, and **both original open cores plus the open neck chart cover ALL sewn points**.
6. `WentworthPlumbingOriginalNeckCoreTransitions.lean`: on actual original sewn quotient points, identifies the neck chart with the unchanged marked positive chart (`z_+`) on the outer half, and with `t/z_-` on the minus half; proves exact nonzero holomorphic reciprocal derivative `-t/z_-²`.
7. `WentworthPlumbingOriginalExteriorOpenCore.lean`: constructs the genuine ORIGINAL uncut complex-curve open exterior as complement of the image under its original marked inverse chart of the CLOSED physical disk, proves that disk image compact/closed using the repo's original complex-fibre compactness/Hausdorffness, and shows the open exterior lies in the cut while excluding the actual seam.
8. `WentworthPlumbingOriginalExteriorCoreSeamCharacterization.lean`: proves exactly that a point of the ORIGINAL closed cut is outside the original exterior OPEN core iff it is on the genuine original marked physical seam, using the actual complex polar coordinate identity.
9. `WentworthPlumbingOriginalExteriorOpenEmbeddings.lean`: proves the surviving positive and negative original compact-curve OPEN exteriors embed OPENLY into the ACTUAL sewn quotient, with images EXACTLY the previously proved open plus/minus global cores. Does not falsely treat a boundary-containing cut as open.
10. `WentworthPlumbingOriginalLiftedCoreCharts.lean`: takes already constructed ORIGINAL chosen analytic charts in `ComplexFibreChartedSpace`, restricts them to the original exterior opens and lifts them through those actual open embeddings to genuine `OpenPartialHomeomorph CutGlued ℂ` charts. Proves the original point at which each chart is chosen lies in that lifted chart's source.
11. `WentworthPlumbingOriginalGlobalChartedSpace.lean`: uses the just-proved OPEN three-way cover to choose one of these real original positive/negative core charts or the actual neck chart at EVERY sewn quotient point; constructs a GLOBAL `ChartedSpace ℂ CutGlued` with verified pointwise source coverage, without a free atlas input.
12. `WentworthPlumbingOriginalCoreHolomorphicInputs.lean`: reuses existing accepted/source original full complex-fibre chosen-chart holomorphic transition theorem and derives arbitrary original chosen-core-to-marked-chart analytic inputs; records the actual negative original marked-chart-to-neck transition `t/w` is complex differentiable with nonzero original Jacobian.

Targeted source-only repair commits in this iteration adjusted open-seam predicate elaboration, original open-set membership rewriting, the homeomorphism construction via the standard open-embedding API, original neck chart's range, original boundary inclusion orientation and actual original chosen-chart transition arguments.

### Mathematical status at this iteration boundary

- **G1C-2B(i–iii): SOURCE-CANDIDATE FILLED.** The exact old OPEN NECK IMAGE, open embedding and continuous inverse are now source-level theorem declarations on the ORIGINAL global sewn quotient. They use original saturated chart-open slices; NO invariance-of-domain assumption and NO abstract prescribed sewing homeomorphism.
- **G1C-2C: SOURCE-CANDIDATE TOPOLOGICAL CHARTED SPACE.** The unchanged original compact-curve chosen charts are lifted through proved open surviving core embeddings; along with the physical reciprocal neck chart they cover every quotient point and define a genuine `ChartedSpace` candidate.
- **G1C-2D: FIRST STILL MISSING MATHEMATICAL THEOREM.** Prove the complete set of complex-holomorphic transition identities among ALL selected original positive/negative chosen core charts and the actual sewn neck chart (including overlaps of lifted charts), establish the appropriate `IsManifold` compatibility structure rather than just a `ChartedSpace`. The original source already proves chosen-to-chosen analyticity, and the actual + identity / - reciprocal t/w transition is source-level available, but their universal composition and sheaf-level atlas compatibility on the sewn quotient have not yet been assembled.
- **G1C-3: OPEN.** The one fixed-curve family has a jointly open `(t,z)` neck and holomorphic `t/z`, but its t-indexed Sigma point carrier is NOT yet a jointly topologized proper holomorphic smoothing, and its stable nodal central fibre at t=0 is not constructed.
- **G1C-4: OPEN.** Identify the actual physical harmonic Dirichlet solutions/Neumann jump of the SAME resulting smoothed compact curve with the sewn compact-exterior operators, including the physical conformal metric and length factors and matched H¹ graph-core density.
- **G2: OPEN.** Actual globally geometric primed Neumann jump determinant, Schatten/Fredholm or relative-zeta realization, determinant continuity and the normalized shrinking-seam limit `1/2`.
- **G3: OPEN.** Original BFK gluing and shrinking disk determinant with zero-mode and length normalizations on this SAME original family.
- **G4: OPEN.** Genuine family A-normalized holomorphic differentials, Fay/period matrices, Arakelov measure, prime form, and complete physical Polyakov–Alvarez anomaly.
- **G5: OPEN.** Original Faltings/delta degeneration, genus-one constant and final unconditioned Wentworth bosonization normalization.

### Verification limitations

GitHub read-back confirmed all 12 new Lean source files are present. A STATIC text scan detected no literal `sorry`, `admit`, or `axiom` declarations in these newly authored files. This is **NOT** Lean elaboration, theorem-kernel verification, an axiom audit, or mathematical certification. Per user instruction neither local nor GitHub Actions compilation was performed. There were no new branches or merges.

**Next exact first leaf:** GLOBAL HOLOMORPHIC `IsManifold` compatibility of the concrete sewn charted-space transition maps, followed by one proper holomorphic t-family and central node. The neck open-image gap should not be reproved from scratch, and Fourier model/zeta arithmetic should not be duplicated.
