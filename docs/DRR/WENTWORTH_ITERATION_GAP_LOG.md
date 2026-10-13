# Wentworth — permanent iteration-by-iteration remaining-gap log

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Working branch:** `codex/wentworth-branch`  
**Last refreshed:** 2026-10-12 (America/New_York), fifth G1C iteration: true joint-neck open chart and punctured-family topological compact-preimage properness  
**Primary objective:** formalize original Wentworth bosonization normalization from actual global Riemann surfaces, not merely the reverse conditional recurrence.

## Update convention for EVERY iteration

1. Read the CURRENT branch head and inspect related existing modules before producing more source.
2. Append a dated iteration entry HERE, with concrete module names/commits, exact mathematical consequences and outstanding assumptions; simultaneously refresh the detailed `WENTWORTH_BISECTION_GAP_REGISTER_2026-10-12.md`.
3. Give every gap one of **source-candidate**, **partially addressed**, **mathematically open**, or **kernel-verified**. `source-candidate` explicitly does NOT mean elaborated Lean.
4. Bisection must identify the first original-geometric theorem not produced. Do not promote a conditional theorem, an externally supplied family/metric, or a bare determinant number into a completed genuine geometric proof.
5. Never equate a local cut-and-sewn quotient with a proper holomorphic smoothing family without an actual complex analytic atlas and t-dependence.
6. Per current user instruction, no Lean compilation/CI/new branch. Reuse prior producers and commit on the EXISTING branch.

## Current remaining-gap table — latest iteration 2026-10-12, relative joint-neck chart and topological properness

| ID | Substantive target | Current status | Exact next unsolved junction |
|---|---|---|---|
| G1A | Original one-cap real/complex exterior DtN on maximal H¹; exact two-circle physical normal and rank-one correction | **Source-candidate** | Kernel acceptance/axiom provenance remains untested at user's no-build instruction; full complex harmonic PDE converse is not asserted |
| G1B | True angular sewing on Haar L², two-cap scaled DtN, zero/length accounting, rank-one correction and small-mass constant kernel | **Source-candidate** | Identify these with actual cut-surface physical harmonic boundary operators in a global analytic smoothing |
| G1C-1 | Two fixed original compact curves/charts, genuine disk cuts for small nonzero t, no-collapse quotient, scalar descent, compact/Hausdorff fibres | **Source-candidate; underlying fixed-t geometry assembled** | Kernel acceptance untested; proper analytic total-family construction remains G1C-3 |
| G1C-2 | Fixed-t sewn complex-analytic curve | **SOURCE-CANDIDATE: nine holomorphic chart-transition cases and constructed `IsManifold (modelWithCornersSelf ℂ ℂ) ω`, uncompiled** | Kernel acceptance pending by instruction; total-family holomorphic atlas remains G1C-3 |
| G1C-3 | Actual t-varying holomorphic total family, properness, central node | **SOURCE-CANDIDATE JOINT NECK open embedding/chart with holomorphic local parameter; source-candidate compact-preimage topological properness over D*; NOT a holomorphic total family** | **FIRST OPEN GEOMETRIC FRONTIER:** original fixed-core two-dimensional charts and complete jointly holomorphic atlas, fibre topology comparison; proper holomorphic projection and nodal t=0 fibre remain open |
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


## Iteration 2026-10-12 — G1C-2D complete original chart transitions and G1C-3 joint family topology

**Baseline branch head**: `2035daf026e01a8a8135cd96fd91ad464e24bb0e`  
**Newest mathematics source commit before this log**: `12bd314288d1e195393901cfc96003bc9269b90e`  
**Execution policy**: existing `codex/wentworth-branch`, no branch creation, Lean/lake compilation, GitHub CI/Actions, axiom certification or duplicate detached Fourier modeling.

### Mathematical bisection of the former first open leaf G1C-2D

The previous iteration built a REAL `ChartedSpace ℂ` on the ORIGINAL quotient of the two compact complex curves, using the correct t/z neck and unchanged original chosen-core charts, but it had not discharged ALL analytic transition pairs.

This iteration addressed that precise leaf by breaking the true atlas into nine ordered pairs:

| From | To | Exact source producer / status |
|---|---|---|
| Original positive core | Original positive core | Existing original chart-transition theorem restricted/lifted; NEW analytic theorem candidate |
| Original negative core | Original negative core | Same construction on the independent original negative compact curve; NEW analytic theorem candidate |
| Original positive core | True neck | Exact same original curve-point witness and marked coordinate; NEW source-wide holomorphy candidate |
| True neck | Original positive core | Inverse comparison of actual partial homeomorphisms and original marked-to-chosen transition; NEW candidate |
| Original negative core | True neck | Actual t/w of unchanged negative marked coordinate, with denominator nonzero from original geometry; NEW candidate |
| True neck | Original negative core | Analytic inverse of the explicitly constructed original reciprocal partial homeomorphism composed with original chosen/marked inverse; NEW candidate |
| Positive core | Negative core | Empty ACTUAL source, because original exterior open cores lie in opposite sides of the physical sewn quotient; NEW candidate |
| Negative core | Positive core | Same empty-source proof in reverse; NEW candidate |
| True neck | True neck | Actual identity on neck chart overlap; NEW candidate |

### Source modules added (13 files)

1. `WentworthPlumbingOriginalCoreCoreAnalyticTransitions.lean` — generic honest `OpenPartialHomeomorph` restriction lemma (restricted chart transitions equal old originals on their true source); actual plus/plus and minus/minus sewn lifted transition analyticity via `lift_openEmbedding_trans` and existing `ComplexFibreGlobalTransitions`.
2. `WentworthPlumbingOriginalCoreNeckAnalyticComposition.lean` — original marked-to-chosen analytic inverse and both chosen/marked directions, analytic t/z on the genuine nonzero coordinate locus, and analytic chosen-to-sewn-neck/neck-to-chosen scalar compositions for the original negative cap.
3. `WentworthPlumbingOriginalLiftedCoreChartEvaluation.lean` — genuine sewn lifted old-core chart value equals the unchanged chosen coordinate on each original compact-fibre point, and its inverse recovers precisely that old sewn point, both signs.
4. `WentworthPlumbingOriginalMixedChartPointwise.lean` — actual chosen-core-to-physical-neck transitions, on concrete ORIGINAL same-point witnesses: positive old marked identity, negative true t/w.
5. `WentworthPlumbingOriginalPlusCoreNeckAnalytic.lean` — source-exhaustiveness of the actual positive sewn mixed transition: every source point comes from an original plus exterior curve point and real OUTER neck coordinate, forcing analytic agreement on the COMPLETE transition domain.
6. `WentworthPlumbingOriginalMinusCoreNeckAnalytic.lean` — negative sewn mixed source-exhaustiveness using the opposite strict INNER neck coordinate, and full negative core-to-neck AnalyticOnNhd via t/old-marked.
7. `WentworthPlumbingOriginalPlusNeckInverseAnalytic.lean` — generic EXACT reverse analytic comparison of partial homeomorphisms sharing original source-value agreement; applies original marked-to-chosen analytic inverse to the TRUE sewn positive neck-to-core transition.
8. `WentworthPlumbingOriginalReciprocalOpenPartial.lean` — constructs the ACTUAL original holomorphic reciprocal t/w as an OpenPartialHomeomorph of ℂ punctured at 0, with inverse itself and analyticity of both directions; the physical complex parameter t!=0 is explicit.
9. `WentworthPlumbingOriginalMinusNeckInverseAnalytic.lean` — builds actual original negative mixed partial comparison `(oldChosen.symm.trans marked).trans(original t/w)`, proves source containment and exact value agreement on the full ACTUAL sewn transition domain, and derives reverse analyticity via original marked-to-chosen and the genuine reciprocal inverse.
10. `WentworthPlumbingOriginalOppositeCoreDisjoint.lean` — proves actual positive/negative original exterior open cores disjoint, each lifted old chart supported on its original core, so the two cross-component chart transitions have EMPTY source.
11. `WentworthPlumbingOriginalGlobalIsManifold.lean` — explicit original three-type chart family; all NINE ordered transition cases; uses exactly the repository's existing `ComplexFibreIsManifold` proof pattern with `AnalyticOnNhd.contDiffOn_of_completeSpace` and `isManifold_of_contDiffOn` to construct a complex C^ω `IsManifold` theorem candidate on the ACTUAL original compact Hausdorff sewn fibre.
12. `WentworthPlumbingOriginalTotalFamilyTopology.lean` — constructs the ORIGINAL parameter-dependent prequotient `Σ t, Sum(original fixed-curve cuts at a(t))` inside a single fixed ambient punctured-parameter-disk × original-plus/minus-complex-fibre product; equips the sewn TOTAL dependent carrier with the correct quotient topology and proves the true complex parameter projection continuous.
13. `WentworthPlumbingOriginalFixedFamilyAnalyticFibres.lean` — attaches the candidate complex `IsManifold`, compactness and Hausdorffness to EVERY nonzero sewn fibre of the ONE fixed original marked-curve family; constructs the continuous inclusion of an original individual cut/quotient fibre into the jointly topologized total sewn family and keeps its complex t parameter literal.

An existing source module `WentworthPlumbingOriginalPlusCoreNeckAnalytic.lean` was refactored to expose its exact `source containment + EqOn` comparison so the reverse case reuses the SAME real original geometric witnesses. One source-level geometric marked-chart substitution was repaired. These are not independent new geometry assumptions.

### Precise completed-versus-open boundary

- **G1C-2D (all actual source-level pairwise chart transition cases):** SOURCE-CANDIDATE FILLED. At fixed nonzero t the original sewn point quotient now has an explicit complex C^ω `IsManifold` source endpoint, derived from all nine actual chart pair cases and the existing accepted/source original compact-fibre analytic chart theorems. It has NOT been elaborated/compiled; this is not a certified Lean or proven paper result.
- **G1C-3A (family topology):** PARTIALLY FILLED. The ORIGINAL total-family point topology is now defined from genuine continuously varying original complex-curve points with t-dependent cut inequalities rather than a disjoint sigma topology. The actual original family parameter projection and fixed-t fibre inclusion maps have continuous source candidate theorems.
- **G1C-3B (FIRST remaining mathematical leaf):** The already constructed jointly open `(t,z)` neck domain must be made an ACTUAL **holomorphic open chart** of the NEW joint total-family topology; prove its map to total points continuous, injective, OPEN with continuous inverse on its image, with the original fibrewise analytic neck charts. Construct/attach joint original-plus/minus fixed-core charts. Show induced fibre topology agrees with the old `X_t` quotient topology and that these are jointly complex-analytic transitions. Then establish proper holomorphic projection over a punctured disk, plus stable nodal central fibre at t=0. Having compact analytic individual fibres or a continuous projection is NOT a proof of a proper holomorphic total family.
- **G1C-4:** Still mathematically OPEN: matched global original harmonic Dirichlet/normal PDE solutions on the SAME holomorphic family and identification with the source-built two-cap sewn Dirichlet-to-Neumann operator, with conformal/Arakelov metric, radius and boundary length normalization.
- **G2:** Still OPEN: actual original physical primed jump spectral determinant, Schatten/Fredholm or relative-zeta identification and normalized t→0 limit 1/2.
- **G3:** Still OPEN: global BFK gluing and shrinking disk determinant on the same X_t, including true zero/length sectors.
- **G4:** Still OPEN: global normalized periods/Fay/prime-form/Arakelov canonical densities and physical Polyakov–Alvarez anomalies.
- **G5:** Still OPEN: actual Faltings/delta degeneration, genus-one anchor, and original unconditional Wentworth bosonization coefficient.

### Certification statement

All 13 new Lean source modules were retrieved from the existing branch during this iteration. One documentation-only line in the `IsManifold` module initially began with the phrase `axiom audit`; this was rewritten to avoid a false static proof-hole flag. No `sorry`, `admit` or declared custom `axiom` proof holes are intended. **This is a text inspection, not Lean compilation, elaboration, kernel acceptance, recursion axiom audit or mathematical certification.** The existing imported dependency graph may still contain incomplete assumptions. No builds/CI/Actions, new branches, or unrelated merges.

**Next iteration mathematical focus:** the actual `(t,z)` neck chart **in the joint total-family topology**, its open image, inverse, and holomorphic transition with the two UNCHANGED original core families, followed by the stable nodal central fibre. Avoid revisiting the already source-filled fixed-t chart compatibility or detached Fourier/determinant models.


## Iteration 2026-10-12 — G1C-3B joint neck open embedding and original punctured-family topological properness

**Starting GitHub head:** `43c9e16861e7136d1f0e2cd69175bbfaf7da7009`  
**Last new mathematical source head before logging:** `b56841d3f12301f538c9d249468e7cfbee5dbcab`  
**Mode:** 10 NEW Lean source files and targeted source fixes, existing `codex/wentworth-branch`, no Lean/lake compilation, GitHub Actions, new branch or unrelated merge. ALL claims below are SOURCE-LEVEL UNCOMPILED theorem candidates.

### Dependency bisection and exact new theorem boundary

The previous iteration constructed ONE topology on the real original total family from the parameter-dependent moving cuts in a FIXED ambient complex point space `D* × (C_plus(ℂ) ⊔ C_minus(ℂ))`, and a source candidate `IsManifold` on each nonzero sewn compact fibre. The remaining first leaf was that the TRUE joint map `(t,z) ↦ [original cut surface point]` had not been proved a genuine OPEN local coordinate map into that total topology.

**G1C-3B-relative neck source chain:**

1. For a real OPEN `W ⊂ ℂ²` in the actual joint neck, define two TRUE original fixed-curve families of open marked-chart slices: positive `(t,p)→(t,chart_+(p))`, negative `(t,q)→(t,t/chart_-(q))`. Both are proved open where the actual original chart exists (negative coordinate nonzero), in ONE fixed ambient parameter × original-complex-curve topology. `WentworthPlumbingOriginalJointRawNeckSlices.lean`.
2. These original moving-cut slices restrict, for each true nonzero t, to exactly the PREVIOUS genuine fixed-t original `neckSliceUnion` and remain invariant under the complete actual sewn equivalence relation. That proves their genuine total quotient images open; arbitrary quotient maps are NOT assumed open. `WentworthPlumbingOriginalJointSeamSaturation.lean`.
3. Prove the ACTUAL `jointNeckPoint` image of W equals those original saturated quotient images, preserving the complex t parameter and the true reciprocal old curve chart. `WentworthPlumbingOriginalJointNeckImageEquality.lean`.
4. Derive that `jointNeckPoint` is OPEN in the joint original total-family topology. Its INJECTIVITY follows because equality of total points forces the SAME t, then the PREVIOUS actual fixed-fibre original neckPoint injectivity. `WentworthPlumbingOriginalJointNeckOpenInjective.lean`.
5. Prove JOINT continuity through the MOVING physical circle `|z|=sqrt(|t|)`: this radius is continuous; its inner and outer half-collars are CLOSED and cover the open relative neck. Their maps into the moving-cut PREQUOTIENT are continuous through the SAME ORIGINAL plus inverse chart `chart_+^{-1}(z)` and minus inverse chart `chart_-^{-1}(t/z)` in the FIXED ambient topology. On the equal-radius overlap, the true original sewn seam identifies the maps exactly. Apply the closed-cover pasting lemma and the actual total sewing projection continuity. `WentworthPlumbingOriginalJointNeckContinuous.lean`.
6. Assemble all three independent conditions into `IsOpenEmbedding jointNeckPoint`. This is a genuine relative **OPEN TOPOLOGICAL** two-complex-dimensional neck, with continuous inverse on an OPEN image in the actual total original t-family. `WentworthPlumbingOriginalJointNeckOpenEmbedding.lean`.
7. Construct the local ACTUAL `OpenPartialHomeomorph TotalPoints (ℂ×ℂ)` from that relative open embedding and the open joint coordinate subtype. At EVERY true neck point its actual chart value equals the SAME original coordinate `(t,z)`. On the entire chart target, the ACTUAL family parameter `π∘chart^{-1}` is literally the FIRST complex coordinate and is analytic there. The ORIGINAL joint plus/minus reciprocal change `(t,z)↦(t,t/z)` is also proved jointly complex analytic, involutive away from zero. `WentworthPlumbingOriginalJointNeckOpenChart.lean`; `WentworthPlumbingOriginalJointNeckProjectionAnalytic.lean`.

**Independent punctured-topological-properness chain:**

8. The ORIGINAL moving forbidden coordinate disks `p∈originalChart.source, |originalChart(p)|<sqrt(|t|)` are OPEN in each FIXED product `D*×C_±(ℂ)`. Therefore the allowed original moving cuts form a CLOSED subset of the FIXED product of parameter with the two original projective complex curves. The actual total prequotient map has exactly that image, and is a CLOSED EMBEDDING for its already defined induced topology. `WentworthPlumbingOriginalMovingCutClosed.lean`.
9. For EVERY compact `K⊂D*`, the product `K×(C_+(ℂ)⊔C_-(ℂ))` is compact by the repo's ALREADY proved projective complex-curve compactness; its intersection with the CLOSED original moving cut is compact. Map that compact raw set continuously under the ACTUAL surjective parameter-preserving sewing quotient: the image is EXACTLY `π^{-1}(K)`, hence compact. This proves the **compact-preimage topological properness condition over the PUNCTURED t-disk**, without a false leap from merely compact individual fibres. The result is also stated for compact complex-plane subsets lying inside D*. `WentworthPlumbingOriginalPuncturedFamilyProper.lean`.

### Concrete sources and correctness boundary

**10 new modules:** `WentworthPlumbingOriginalJointRawNeckSlices`, `WentworthPlumbingOriginalJointSeamSaturation`, `WentworthPlumbingOriginalJointNeckImageEquality`, `WentworthPlumbingOriginalJointNeckOpenInjective`, `WentworthPlumbingOriginalJointNeckContinuous`, `WentworthPlumbingOriginalJointNeckOpenEmbedding`, `WentworthPlumbingOriginalMovingCutClosed`, `WentworthPlumbingOriginalPuncturedFamilyProper`, `WentworthPlumbingOriginalJointNeckOpenChart`, `WentworthPlumbingOriginalJointNeckProjectionAnalytic` (all `.lean`, `RequestProject/Archimedean`). Additional small source edits correct the same-fibre `Sigma` injectivity proof via `sigma_mk_injective`, the orientation of a fixed-fibre quotient image comparison, and the actual chart inverse/function equality direction in the local analytic parameter result.

**GitHub static read-back:** all ten new files read successfully, 88,299 UTF-8 characters, no literal line beginning with `sorry`, `admit`, or `axiom`. This is NOT Lean compilation, elaboration, kernel acceptance, recursive axiom certification or validation of import correctness. No CI/Actions run was initiated. The first source-only `IsManifold` and other previous dependency modules are likewise uncompiled candidates.

### Latest precise remaining gaps, ranked

- **G1C-3B1 (joint original neck): SOURCE-CANDIDATE FILLED.** ACTUAL `(t,z)` joint sewn neck map has complete source-level continuity, injectivity, open image, homeomorphism onto that image and a genuine local two-complex-dimensional open partial chart; local family parameter is holomorphic as its first coordinate.
- **G1C-3B2 (original joint core holomorphic atlas): FIRST MATHEMATICALLY OPEN LEAF.** Construct true **jointly open** original positive/negative fixed-core chart embeddings into the SAME original total-family topology, and lift their existing original complex-fibre chosen holomorphic charts to **two-dimensional complex** coordinates `(t,u)`; prove coverage with the already built relative joint neck and all relative analytic transition laws (positive identity, negative `(t,z)↦(t,t/z)`, and both old original chosen-core changes). A chart just for the neck is NOT a global complex surface.
- **G1C-3B3 (fibre-topology comparison): OPEN.** The earlier source proves continuous inclusion of each original compact `X_t` into the total family; prove the old fixed-t quotient topology is exactly the induced topology of the newly assembled total space, and that the global relative complex atlas restricts to the old fixed-t `IsManifold` structure.
- **G1C-3C (topological properness over D*): SOURCE-CANDIDATE FILLED.** Actual compact-preimage property for ALL compact parameter subsets of the noncentral disk, derived from closed moving original cuts in a fixed compact-curve product; no holomorphic proper map is yet constructed.
- **G1C-3D (proper holomorphic projection / central node): OPEN.** Once the joint original core atlas is constructed, prove the full complex-analytic surface/manifold and relative holomorphic submersion over `D*`, then construct the stable original separating nodal central fibre at `t=0` with proper extension/flatness and the original marked-point geometry. The current total family is ONLY over `t≠0`.
- **G1C-4 (physical harmonic DtN jump and metric): OPEN.** Matched global Dirichlet harmonic-source trace/normal proof for the SAME original holomorphic family; Arakelov/conformal density and boundary arclength factors.
- **G2 (physical primed jump determinant / normalized 1/2): OPEN.**
- **G3 (actual BFK/disk spectral gluing): OPEN.**
- **G4 (actual Fay/period/Arakelov/Polyakov–Alvarez): OPEN.**
- **G5 (Faltings delta/genus-one constant/final bosonization): OPEN.**

**Next iteration first leaf:** lift the TWO UNCHANGED ORIGINAL projective compact-curve core charts to the actual joint total-family topology, prove their images open and their jointly complex-analytic transition maps with the relative neck. Do not regenerate detached Fourier/zeta algebra, and do not claim the stable central degeneration before `t=0` is really built.
