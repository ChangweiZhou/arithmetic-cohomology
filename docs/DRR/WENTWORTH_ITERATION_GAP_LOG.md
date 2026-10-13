# Wentworth — permanent iteration-by-iteration remaining-gap log

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Working branch:** `codex/wentworth-branch`  
**Last refreshed:** 2026-10-12 (America/New_York), thirteenth G1C iteration: FULL physical original seam kernel closed, corrected topology identified with physical quotient, global closed quotient and T2/Hausdorff total-space theorem candidates  
**Primary objective:** formalize original Wentworth bosonization normalization from actual global Riemann surfaces, not merely the reverse conditional recurrence.

## Update convention for EVERY iteration

1. Read the CURRENT branch head and inspect related existing modules before producing more source.
2. Append a dated iteration entry HERE, with concrete module names/commits, exact mathematical consequences and outstanding assumptions; simultaneously refresh the detailed `WENTWORTH_BISECTION_GAP_REGISTER_2026-10-12.md`.
3. Give every gap one of **source-candidate**, **partially addressed**, **mathematically open**, or **kernel-verified**. `source-candidate` explicitly does NOT mean elaborated Lean.
4. Bisection must identify the first original-geometric theorem not produced. Do not promote a conditional theorem, an externally supplied family/metric, or a bare determinant number into a completed genuine geometric proof.
5. Never equate a local cut-and-sewn quotient with a proper holomorphic smoothing family without an actual complex analytic atlas and t-dependence.
6. Per current user instruction, no Lean compilation/CI/new branch. Reuse prior producers and commit on the EXISTING branch.

## Current remaining-gap table — latest iteration 2026-10-12, original full-disk quotient T2 source-candidate closed; next analytic central node/flatness

| ID | Substantive target | Current status | Exact next unsolved junction |
|---|---|---|---|
| G1A | Original one-cap real/complex exterior DtN on maximal H¹; exact two-circle physical normal and rank-one correction | **Source-candidate** | Kernel acceptance/axiom provenance remains untested at user's no-build instruction; full complex harmonic PDE converse is not asserted |
| G1B | True angular sewing on Haar L², two-cap scaled DtN, zero/length accounting, rank-one correction and small-mass constant kernel | **Source-candidate** | Identify these with actual cut-surface physical harmonic boundary operators in a global analytic smoothing |
| G1C-1 | Two fixed original compact curves/charts, genuine disk cuts for small nonzero t, no-collapse quotient, scalar descent, compact/Hausdorff fibres | **Source-candidate; underlying fixed-t geometry assembled** | Kernel acceptance untested; proper analytic total-family construction remains G1C-3 |
| G1C-2 | Fixed-t sewn complex-analytic curve | **SOURCE-CANDIDATE: nine holomorphic chart-transition cases and constructed `IsManifold (modelWithCornersSelf ℂ ℂ) ω`, uncompiled** | Kernel acceptance pending by instruction; total-family holomorphic atlas remains G1C-3 |
| G1C-3B | Noncentral joint original-curve family over punctured t-disk | **SOURCE-CANDIDATE: full original ℂ² ChartedSpace, nine real jointly analytic chart transition cases, IsManifold C^ω, and holomorphic parameter projection in every selected chart** | No Lean elaboration/kernel acceptance by instruction; still need compare each prior fixed-t complex fibre topology with the new total-space fibre topology |
| G1C-3C | Topological properness over punctured t-disk | **SOURCE-CANDIDATE compact-preimage theorem from fixed compact original curves and closed moving cuts** | Proper HOLOMORPHIC morphism certification requires actual accepted total-space atlas and source correctness; does not include t=0 |
| G1C-3D1 | Original central t=0 point set/topology and the local analytic equation | **SOURCE-CANDIDATES:** exact marked-point central Quot, open local Ω⊂ℂ² with t=zw, special fibre two axes intersecting once, Mumford ℂ[t,x,y]/(xy−t) reused | Full analytic structure-sheaf stalk ℂ{z,w}/(zw), algebraic/analytic base-change and actual node identification are NOT yet certified |
| G1C-3D2 | Compare local noncentral zw=t with the EXISTING original sewn family and original central marked curves | **SOURCE-CANDIDATES:** (z,w)↔(t=zw,z) homeomorphism on nonzero region, old joint-neck open embedding, two original marked-axis branch maps with unique common node | Need whole extended local topology to be an open embedding and glue analytic charts across t=0 |
| G1C-3E0 | Corrected unpunctured family topology over original curves | **SOURCE-CANDIDATE:** prior 3-piece defect identified; the FIVE-SOURCE topology jointly glues old D* family, original central marked Quot, analytic node Ω and both full-disk original projective curve exteriors. All five source maps and t projection continuous | No Lean elaboration or kernel checks by instruction; must prove global separation/properness in THIS topology |
| G1C-3E1 | Node Ω is OPEN EMBEDDED in the CORRECTED five-source topology | **TENTH-ROUND SOURCE-CANDIDATE FILLED:** explicit original plus/minus node↔core homeomorphisms onto open marked annuli via t/z and t/w, all FIVE arbitrary-open source tests, corrected `IsOpenEmbedding`, genuine corrected global node `OpenPartialHomeomorph`, exact local parameter t=zw analytic | Not kernel verified; still need analytic central local-ring identification, Hausdorff/proper/flat extension |
| G1C-3E2a | Old D* analytic family as open subspace of corrected extension | **TENTH-ROUND SOURCE-CANDIDATE FILLED:** both FULL-CORE nonzero-t preimage tests now proved, then repaired `oldIntoExtended_isOpenEmbedding`; all old chosen charts lifted and old joint-neck ↔ corrected central node analytic on both full transition sources | Still need compare old individually constructed fixed-t fibre structures with fibres induced by corrected extension |
| G1C-3E2b | BOTH unchanged original full-disk curve-core open charts | **SOURCE-CANDIDATE FILLED (prior round):** true old plus/minus full-disk core `IsOpenEmbedding` in corrected topology; chosen original `(t,u)` relative charts through t=0, both real anchor-source covers | Transition compatibility with the node has now been sourced in G1C-3E2c; no kernel certification |
| G1C-3E2c | Full corrected global complex two-dimensional total atlas and holomorphic parameter | **TENTH-ROUND SOURCE-CANDIDATE FILLED:** one globally covering original `ChartedSpace ℂ²`; old plus/plus and minus/minus analytic, opposite cores empty; BOTH core→node and BOTH node→core two-variable analytic transitions on entire TRUE sewn partial-source domains; node self analytic; source-level `IsManifold (modelWithCornersSelf ℂ ℂ²) ω`; `extendedParameter` holomorphic in EVERY selected chart with t on cores, t=zw at node | Not a proof of proper/flat holomorphic morphism or node analytic stalk; all original 17 Lean modules uncompiled |
| G1C-3D3 | Central analytic local stalk and ORIGINAL two-branch normalization | **MATHEMATICALLY OPEN** | Identify actual convergent analytic germs at original node with `ℂ{z,w}/(zw)`; compare to already reused Mumford polynomial `NodeRing`; prove original marked curve normalization maps analytically |
| G1C-3E3a-R1 | Original full-disk CLOSED moving-cut raw family and compact base-slice preimages | **SOURCE-CANDIDATE FILLED (round 11):** true original allowed raw complement closed in full parameter×two fixed original compact curves; entire two original central curves uncut; compact raw preimages for arbitrary compact K including t=0 | Still no Lean compilation or recursive source axiom audit |
| G1C-3E3a-R2 | ACTUAL physical full raw→sewn joint continuity through shrinking t=0 seam | **SOURCE-CANDIDATE FILLED (round 12):** real old marked reciprocal wedge continuity and exact physical point equality; all FIVE full raw open regions supply continuous sewing; `fullRawSewing_continuous` | Kernel acceptance untested by explicit no-build instruction |
| G1C-3E3a-R4 | Full original sewn compact parameter-preimages across t=0 | **SOURCE-CANDIDATE FILLED (round 12):** literal continuous surjective parameter-preserving physical sewing image of original compact closed raw K-slices; `fullProjection_compactPreimage` unconditional on global sewing continuity | Combined with new T2 source candidate, gives topologically separated compact-preimage family, NOT yet a proper flat analytic morphism |
| G1C-3E3a-R5a | Exact GLOBAL physical sewing equivalence graph | **THIRTEENTH ROUND SOURCE-CANDIDATE FILLED:** true full-disk seam triples `(t,z,w)` satisfy `zw=t`, `|z|=|w|=sqrt(|t|)`, shrink at zero to precisely two original marked centers. Nonzero old `CutGlued` cross-noncollapse supplies CONVERSE. Full sewing kernel EXACTLY diagonal ∪ both oriented physical seam graphs; compact and CLOSED over each compact K, then globally CLOSED by locally compact parameter neighborhoods | This is on the ORIGINAL full raw topology, not a free abstract equivalence; uncompiled |
| G1C-3E3a-R5b | Sewn topology equals the genuine full moving-cut raw quotient topology | **THIRTEENTH ROUND SOURCE-CANDIDATE FILLED:** REAL analytic node Ω split into two CLOSED sectors `|w|≤|z|`, `|z|≤|w|`. Both have continuous ORIGINAL marked-projective-curve raw sections whose physical sewing equals node attachment at t=0 and t≠0. Sector closed-cover detects arbitrary node opens. Other four source tests use true old/central primitive quotient and both full-core raw sections, yielding `fullRawSewing_isQuotientMap` for CORRECTED five-source sewn topology | No unjustified assumption of a global node raw section or of a target T2 structure |
| G1C-3E3a-R5c | Sewn FULL physical quotient map CLOSED, and total T2/Hausdorff | **THIRTEENTH ROUND SOURCE-CANDIDATE FILLED:** saturation of arbitrary original closed raw A is compact and closed on every compact base slice (projection of compact closed equality-kernel subset); local compactness of FULL disk yields global closed saturation and a CLOSED raw quotient map. Every sewn equivalence class is CLOSED and COMPACT inside a compact raw single-t fibre; distinct classes have disjoint raw opens, whose complements descend to disjoint sewn open neighborhoods. Actual `originalExtendedTotal_t2Space_repaired` theorem candidate; NOT Lean-certified | Global topological proper/separatedness addressed at source level. **FIRST NEXT MATHEMATICAL GAP: actual convergent analytic central node local-ring sheaf and normalization**; relative flatness remains open |
| G1C-3E3b | Relative analytic flatness, ordinary node and semistability | **MATHEMATICALLY OPEN** | Prove `zw=t` local flatness on actual analytic structure sheaf, smooth relative map off central node, and any stability/genus criteria for two original components |
| G1C-3F | Old fixed-t analytic fibre equals induced total-fibre structure | **MATHEMATICALLY OPEN** | Prove topology/homeomorphism of each old compact sewn fibre with the induced t-fibre and agreement of complex atlases |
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


## Iteration 2026-10-12 — sixth G1C round: ACTUAL fixed original relative core charts, noncentral complex IsManifold and central point node

**Starting branch head:** `f4f5021bcb319ee0d0fa9a0fe87770c68087c889`.  
**Last mathematical source commit before logging:** `0d3079db713b8eb4019c564332b67868632df57d`.  
**Scope:** 18 NEW source-only Lean modules on the ORIGINAL `codex/wentworth-branch`. None compiled, no lake/CI/Actions, no new Git branch, no new proof axiom, and no irrelevant Fourier/determinant regeneration. The source contains proof candidates only; static proof-hole scans cannot verify kernel acceptance.

### Previous first gap and dependency bisection result

Previous source had a true moving-parameter `jointNeckPoint` open embedding into the joint total-space topology but had no original positive/negative relative core chart family. The bottleneck was not an unknown uniform annulus: the physical seam radius `r(t)=sqrt(||t||)` stays STRICTLY inside the INITIAL fixed marked closed disk radius `R0=exp(a0)`.

**This round constructs fixed ORIGINAL exterior core products `D*×(C_plus\closedDisk(R0))` and `D*×(C_minus\closedDisk(R0))`, which are genuinely independent of t and lie in every smaller real original cut.** Each old fixed exterior equivalence class has a UNIQUE raw representative, since the true sewn equivalence only identifies physical seams of radius strictly below R0. Any OPEN subset of either fixed original core has an OPEN, SATURATED raw sewing preimage in ONE fixed ambient complex-curve product; therefore its actual image is OPEN in the original moving sewn total family. The source separately proves continuity and injectivity, yielding real `IsOpenEmbedding` for BOTH old curve cores.

Any raw original cut point NOT in its fixed exterior is in the INITIAL closed marked disk. Its actual coordinate norm lies between `r(t)` and `R0`, so it is in the REAL jointly open original neck `||t||/exp(b_minus) < ||z|| < exp(b_plus)` (on the negative side using `z=t/w_minus`). This proves the exact REAL covering
`
TotalSewn(D*) = image(fixed plus exterior) ∪ image(fixed minus exterior) ∪ image(jointNeckPoint)
`
with no extra surface hypothesis or lost original annular points.

### New source files, in actual mathematical dependency order

1. `WentworthPlumbingOriginalJointFixedCoreSource.lean` — recut membership of all t-independent original fixed exteriors in every smaller physical t-cut; literal original positive/negative product core→raw→sewn maps, t preserved.
2. `WentworthPlumbingOriginalJointFixedCoreOpenSlices.lean` — initial closed marked disks contain all physical moving seams; fixed exteriors avoid them. Original product/sum fixed-core ambient maps are OPEN EMBEDDINGS; arbitrary original core open slices have open pullbacks to moving raw topology.
3. `WentworthPlumbingOriginalJointFixedCoreSaturation.lean` — singleton original total quotient classes for every fixed exterior point; full sewing saturation of ANY original fixed-core subset, no arbitrary quotient-map openness.
4. `WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings.lean` — true image identities, saturated preimages, open images, continuity, injectivity and **both original fixed-core JOINT `IsOpenEmbedding`** into the same moving original sewn total carrier.
5. `WentworthPlumbingOriginalJointFixedCoreCharts.lean` — old `ComplexFibreChartedSpace` chosen original projective-curve charts multiplied with the actual open complex t-disk coordinate and lifted through those real open embeddings. Creates REAL `OpenPartialHomeomorph TotalPoints (ℂ×ℂ)` for both signs, with anchor source and literal `(t,oldChosenCoordinate)` identities.
6. `WentworthPlumbingOriginalJointFixedCoreNeckCover.lean` — for each original plus cut not in initial exterior, genuine original marked coordinate radius `r(t)≤|z|≤R0` implies neck membership and SAME original sewn point; negative uses actual `z=t/w`. Proves full three-region JOINT cover.
7. `WentworthPlumbingOriginalJointGlobalChartedSpace.lean` — chooses a source-containing REAL original relative chart on each actual sewn total-family point, constructs `ChartedSpace (ℂ×ℂ)` and classifies selected charts as positive core, negative core, or joint neck.
8. `WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions.lean` — both plus-plus and minus-minus relative chosen chart transitions inherit genuine original complex-fibre analytic transition on their WHOLE source, as product with the identity t, transported by Mathlib's genuine open-embedding lift.
9. `WentworthPlumbingOriginalJointOppositeCoreDisjoint.lean` — original fixed plus and minus exterior sewn images disjoint by unique physical equivalence classes; cross-core relative chart overlap sources EMPTY, analytic vacuously.
10. `WentworthPlumbingOriginalJointMixedCoreNeckCoordinates.lean` — from equality of ACTUAL sewn total points, fixed-plus/neck overlap must be OUTER and `z=originalMarkedPlus`; fixed-minus/neck overlap must be INNER and `z=t/originalMarkedMinus`, with the SAME true t. This is not a detached complex scalar compatibility assumption.
11. `WentworthPlumbingOriginalJointMixedAnalyticFormulas.lean` — all four ORIGINAL joint complex scalar transition formulae analytically regular in BOTH complex variables: plus `(t,u)↦(t,F_+(u))`, minus `(t,u)↦(t,t/F_-(u))`, and both true inverses on nonzero domains.
12. `WentworthPlumbingOriginalJointPlusCoreNeckAnalytic.lean` — extracts actual positive original core and real neck witnesses from EVERY point in the complete original sewn relative chart overlap; proves source containment and real equality with original old marked-to-chosen two-variable holomorphic function; source-level analyticity of the ACTUAL plus-core→neck chart.
13. `WentworthPlumbingOriginalJointMinusCoreNeckAnalytic.lean` — identical WHOLE-SOURCE witness argument on the negative compact curve, retaining the TRUE joint complex reciprocal, nonzero marked coordinate and real sewn point identification; actual minus-core→neck source-level analyticity.
14. `WentworthPlumbingOriginalJointReciprocalPartial.lean` — ACTUAL open partial homeomorphism of ℂ² `(t,z)↦(t,t/z)` on `t≠0,z≠0`, with its own holomorphic inverse and exact two-variable analytic composition theorem.
15. `WentworthPlumbingOriginalJointMixedInverseAnalytic.lean` — compares the true source-wide plus/negative sewn mixed transitions with the ORIGINAL invertible holomorphic comparison partial maps. Proves both **neck→plus-core** and **neck→minus-core** reverse transitions holomorphic on their ENTIRE real source, not by assuming a holomorphic inverse.
16. `WentworthPlumbingOriginalJointGlobalIsManifold.lean` — all NINE ordered genuine relative chart transition cases (neck↔neck, plus↔plus, minus↔minus, both plus↔neck, both minus↔neck, plus↔minus empty), then `isManifold_of_contDiffOn` and original source analytic-to-C^ω conversion to construct a **COMPLEX TWO-DIMENSIONAL `IsManifold (modelWithCornersSelf ℂ (ℂ×ℂ)) ω` SOURCE CANDIDATE** on the real entire noncentral sewn total space.
17. `WentworthPlumbingOriginalJointProjectionHolomorphic.lean` — direct ORIGINAL product inverse-chart proof that the actual sewn family projection to its complex t equals the FIRST chart coordinate on the entire target of every positive/negative chosen relative core; reuses previously proved neck case. Consequently the true original relative parameter is holomorphic in ALL real selected relative charts, SOURCE ONLY.
18. `WentworthPlumbingOriginalCentralMarkedNodeTopology.lean` — NEW central point carrier for t=0 formed from BOTH FULL unchanged original projective compact complex curves (without any positive-radius disk cut), identifying ONLY their original chosen marked complex rational points. Primitive central `Quot`, exact generated equivalence, both original curve inclusions injective, unique cross-component pair, closed diagonal-plus-two-singleton equivalence graph, and compact Hausdorff central topological quotient SOURCE CANDIDATES.

Targeted edits in the two mixed whole-source analytic modules expose their exact `source inclusion + EqOn` original holomorphic comparison theorems to avoid duplicated assumptions for the inverse cases. An invalid tentative zero-denominator identity was corrected to derive nonvanishing from the actual original nonzero joint neck; no compilation was used.

### NEW first mathematical frontier and exact status

- **G1C-3B2 (full noncentral relative original analytic atlas): SOURCE CANDIDATE FILLED.** Original two complex-curve cores + true joint neck cover the SAME moving sewn total family, produce selected `ChartedSpace ℂ²`, all nine joint holomorphic transition cases, and source-level complex two-dimensional `IsManifold` for `t≠0`.
- **G1C-3B4 (relative projection holomorphic on D*): SOURCE CANDIDATE FILLED.** The real original parameter t is the literal first complex coordinate of each old core and neck relative chart, not merely a continuous label.
- **G1C-3C (topological properness on D*): SOURCE CANDIDATE from previous iteration.** Compact preimages over every compact subset of punctured disk obtained from actual fixed original compact curves and closed moving cuts. This does not establish a centrally extended proper flat family.
- **G1C-3D1 (central topological point carrier): NEW SOURCE CANDIDATE.** Two original FULL curves glued only at two original marked points, with no collapse and compact Hausdorff topology. This is NOT a nodal analytic space yet.
- **G1C-3D2 (FIRST STILL MATHEMATICALLY OPEN):** Attach a genuine analytic/scheme central nodal germ `zw=0` to the original topological central node, then construct one unpunctured jointly analytic TOTAL family with literal local equation `zw=t`, prove compatibility with the noncentral original sewn charts, prove flatness/relative smoothness off 0 and properness across t=0. Merely adding this central topological Quot to the punctured family is NOT the required extension.
- **G1C-3F (still OPEN):** Prove the old fixed-t compact sewn quotient topology/complex structure is EXACTLY the fibre induced by the globally assembled noncentral total family. Earlier source gives continuous fibre inclusions and separately both analytic structures; a formal equivalence of induced structures is not yet produced.
- **G1C-4 (OPEN):** real original metric-dependent harmonic Dirichlet source, matched H¹ boundary trace/normal and original sewn DtN identification with actual full global geometric family.
- **G2 (OPEN):** actual original primed jump determinant and limiting normalized 1/2; trace-ideal/relative-zeta.
- **G3 (OPEN):** actual original BFK and shrinking disk determinant with physical lengths, metrics and zero mode.
- **G4 (OPEN):** globally attached original normalized Fay/period/Arakelov forms and Polyakov–Alvarez anomaly on SAME extended family.
- **G5 (OPEN):** actual Faltings delta, genus-one reference and final unconditioned bosonization normalization.

### Certification and branch facts

All **18 new source files were read back from GitHub** on the existing branch. Static source inspection detected **zero literal declaration lines beginning `sorry`, `admit`, or `axiom`** in the 18 new files. This does NOT establish Lean elaboration, imported dependency correctness, proof kernel acceptance or recursive axiom provenance; such claims would violate the user's no-compilation instruction. The new `IsManifold`, holomorphic projection and compact central point carrier are **UNCOMPILED PROOF CANDIDATES ONLY**. No local or GitHub CI build/Actions, branch creation, new axioms or unrelated merges were performed.

**Next iteration:** work backward from an actual central stable nodal LOCAL ANALYTIC/scheme model with `zw=t` across `t=0`; establish compatibility with the real ORIGINAL marked/projective compact curve charts and the previously source-built noncentral total-space atlas. Keep the fibre-induced topology/complex atlas comparison in the gap list, then advance global harmonic/metric/DtN identification, not detached model zeta calculations.


## Seventh G1C iteration — 2026-10-12: attach the actual analytic central model zw=t to the old Wentworth family

**Starting existing branch HEAD:** `525b9e27a11cf97300f46903e99c6df0cd5f465f`.  
**Latest source HEAD before log append:** `4846b7650bae028c34135e544a05507a0a997cd6`.  
**Policy:** no new branch; no Lean/lake compilation, GitHub CI/Actions, theorem-kernel check or recursive axiom audit. Each new theorem remains an **UNCOMPILED SOURCE CANDIDATE** (static text alone does not establish successful elaboration). No detached Fourier or duplicate Mumford node algebra was produced.

### Bisection performed

The previous round had (i) one complete SOURCE-LEVEL complex 2-dimensional noncentral family over `D*=\{0}`, with original relative plus/minus core and joint neck charts, (ii) topological compact-preimage properness on D*, and (iii) the central ORIGINAL two-full-curve marked-point Quot, without any analytic node. The first missing mathematical theorem was an analytic local model `zw=t` linked to BOTH original objects.

The present round split that into:

- **A. Local 2D analytic smoothing and central axes.** Use the SAME original marked coordinate cutoffs to construct the OPEN complex two-dimensional region `Ω={(z,w): |z|<exp(b_plus), |w|<exp(b_minus), |zw|<exp(2a0)}` with actual original projection `t=zw`. The parameter is jointly complex-analytic in both complex variables. `t=0` means EXACTLY `z=0 ∨ w=0`, with intersection only `(0,0)`. The TOTAL region itself is open in ℂ²; the singularity is in its CENTRAL FIBRE, not in the ambient two-dimensional complex total surface.
- **B. Exact nonzero interface to the real old sewn family.** The noncentral portion `Ω^×` is in literal one-to-one correspondence with the OLD `JointNeckCoordinate` via `(z,w)↦(t=zw,z)` and inverse `(t,z)↦(z,t/z)`. Both are jointly continuous, with a HOMEOMORPHISM on the same original strict marked-chart radius domain; composing with the old original `jointNeckPoint` yields an ACTUAL open embedding into the already constructed ORIGINAL noncentral total sewn projective-curve quotient. The original local parameter stays `t=zw`; the old real joint chart returns EXACTLY `(zw,z)`, not an independently specified chart.
- **C. Exact t=0 interface to real original central Quot.** Each local axis attaches through the PRE-EXISTING original plus/minus marked inverse chart to its corresponding FULL original projective curve; the old original marked-center coordinate is proved zero. Both maps are injective and their central Quot images meet IFF both complex coordinates are zero—exactly at the SAME original marked-node point, not a new abstract node.
- **D. ONE unpunctured point carrier, topology and parameter.** Construct `ExtendedPoints = OldNoncentralTotal ⊕ OriginalCentralPoints` and one explicit local gluing function on `Ω`, using (B) off zero and (C) at zero. The complex parameter of EVERY glued local point is literally `zw`. Give the extended carrier a FINAL topology from the REAL topological sum of the old original noncentral family, original compact central Quot, and the local analytic node Ω, via their genuine gluing maps. This avoids the mathematically WRONG disjoint-sum topology where noncentral points could not approach the node. The three gluing maps and the extended parameter projection have source-level CONTINUITY results.
- **E. Original local node map noncollapse and OPEN OVERALL IMAGE.** The central zero branch union maps injectively to the true central Quot; away from t=0 the local attachment reduces to the already proved old joint neck injectivity. The full `Ω→ExtendedPoints` attachment is therefore SOURCE-LEVEL INJECTIVE. Prove the two ORIGINAL marked coordinate disks are OPEN in their old compact projective curves; their saturated union is OPEN in the ACTUAL central Quot (both old marked centers lie in both disks). The entire local Ω image has preimages under the new final topology equal to (a) the OPEN old original joint neck, (b) the OPEN central two-marked-disk neighborhood, and (c) all of Ω. Thus the total Ω image itself is OPEN. **This does not yet prove that images of ARBITRARY smaller open subsets of Ω are open, so an open EMBEDDING and continuous inverse are not claimed.**
- **F. Reuse original Mumford node algebra.** Existing `RequestProject/Mumford/NodeCotangentDefect.lean` already constructs `NodeRing R π = R[x,y]/(xy−π)`. Specialize to `R=Polynomial ℂ`, `π=Polynomial.X` to prove `x*y=t`, regularity of t and of the node coordinate regular sequence. The t=0 model is precisely the existing `NodeRing ℂ 0` with `xy=0`. This is an **algebraic model identification**, NOT YET a global sheaf or a proof the completed analytic local ring equals convergent `ℂ{z,w}/(zw)`; no second duplicate node algebra is invented.

### New Lean source modules (10) committed to the EXISTING Wentworth branch

All under `RequestProject/Archimedean/`:

1. `WentworthPlumbingOriginalCentralNodeAnalyticLocal.lean` — open analytic Ω, t=zw complex analytic, central two-axes union with singleton intersection; reused Mumford node zero relation.
2. `WentworthPlumbingOriginalCentralNodeNoncentralComparison.lean` — strict original radius-inequality proof of actual `Ω^× ≃ₜ JointNeckCoordinate` via `(zw,z)↔(z,t/z)`, continuous both ways and jointly analytic forward map.
3. `WentworthPlumbingOriginalCentralAxesMarkedAttachment.lean` — original full plus/minus marked inverse-chart axis maps to the SAME central compact original Quot; center maps to zero; both branch injective, only common image central marked point.
4. `WentworthPlumbingOriginalCentralNoncentralOldFamily.lean` — actual `Ω^×` OPEN EMBEDDING to the ALREADY BUILT old noncentral sewn total family, same old neck image and literal original `t=zw` parameter and old chart identity.
5. `WentworthPlumbingOriginalCentralExtendedCarrier.lean` — one extended real total point carrier and actual piecewise `Ω→ExtendedPoints` attachment (old family off zero, original marked Quot on both axes), with parameter `zw` in all cases.
6. `WentworthPlumbingOriginalCentralExtendedTopology.lean` — new single final gluing topology of the old original punctured family, central marked Quot and local complex Ω, with continuous real gluing inclusions/local map and parameter continuous across zero.
7. `WentworthPlumbingOriginalCentralExtendedLocalInjective.lean` — injectivity of the zero local two-axis branch attachment and entire local model including t=0, preserving original parameter and prior noncentral geometric injectivity.
8. `WentworthPlumbingOriginalCentralMarkedNeighborhoodOpen.lean` — actual two original marked open disks' union is open in the true central Quot, using exact central-equivalence saturation; contains the genuine central original marked point.
9. `WentworthPlumbingOriginalCentralLocalImageOpen.lean` — entire Ω image is open in extended final total topology by explicit open preimages in the three REAL original summands: old neck, central marked disks, local all.
10. `WentworthPlumbingOriginalCentralNodeMumfordAlgebraBridge.lean` — reuse already-checked/source `ArithCoh.Mumford.NodeRing` at `Polynomial ℂ, Polynomial.X`; original x*y=t, base t nonzerodivisor, original regular sequence; central x*y=0.

Two focused source edits corrected the noncomputable extended raw gluing map and original central marked image equality orientations; one edit removed a malformed simplification assignment. **GitHub read-back of all 10 new modules succeeded; static scan found no literal declaration lines starting `sorry`, `admit` or `axiom`. That does NOT certify elaboration, mathematical validity of every tactic, import dependencies, or the Lean kernel.**

### Remaining gaps after seventh iteration (ordered; KEEP current)

1. **G1C-3E1 (FIRST remaining leaf):** Prove `centralLocalIntoExtended` is an **OPEN MAP ON ARBITRARY OPEN SUBSETS OF Ω**, not just a continuous injective map with globally open range. Necessary: for each local open `U⊂Ω`, show (i) its nonzero part has open original-neck image under the already proved old Ω^×↔jointNeck homeomorphism; (ii) its t=0 two-axis restrictions map to OPEN local neighborhoods in the ORIGINAL central marked Quot with node-saturated membership; and (iii) the local component preimage equals U by injectivity. Then `IsOpenEmbedding` and an actual continuous inverse/partial chart on the extended family follow.
2. **G1C-3E2:** Produce a SINGLE genuine holomorphic atlas/analytic structure sheaf on the unpunctured extended original projective curve family. The original old-core ℂ² relative chosen charts and the new local node Ω must jointly cover and agree on ALL real overlaps, with actual old original marked coordinate changes. State and prove appropriate complex manifold/analytic-space structure, the local singular central analytic ring `ℂ{z,w}/(zw)`, and comparison with the reused Mumford algebraic presentation. An open topological local model alone is NOT the full analytic degeneration.
3. **G1C-3E3:** Prove properness across t=0 (the old family has compact-preimage properness only over D*), relative flatness and nodal semistability, including any stability/genus hypotheses required to call the actual old marked central fibre stable.
4. **G1C-3F:** Prove each old fixed-t compact sewn quotient analytic structure equals its induced fibre topology/relative analytic atlas from the extended family, not just continuity of inclusions.
5. **G1C-4:** ORIGINAL metric-dependent global harmonic Dirichlet solutions and physical two-cap Neumann jump identification with boundary H¹ graph/core and actual Arakelov normal factors.
6. **G2:** actual physical primed jump determinant and normalized t→0 factor 1/2 (relative trace ideal/zeta).
7. **G3:** original genuine BFK disk/gluing determinant with metric/length/zero-mode constants.
8. **G4:** global original Fay/period/prime-form/Arakelov and Polyakov–Alvarez anomaly on the SAME degenerating family.
9. **G5:** genuine Faltings delta/genus-one anchor and final original bosonization coefficient without conditional geometry.

**Next bisection:** original t=0 TWO-AXIS neighborhood local openness for ARBITRARY U⊂Ω, then derive the full original `zw=t` open local chart (not just an open total range). Keep source-only/kernelless status explicit; no false claim that the nodal analytic family or its metrics are certified.


## Eighth G1C iteration — 2026-10-12: arbitrarily small original node opens, real zw=t chart, old-family atlas transport

**Starting existing branch HEAD:** `d9cfa4355292d1f2425f70340000c48e0d9d60ff`.  
**Latest mathematics/source repair head before this log:** `fe7cb915c7bf07b1dca275a143906683105d6700`.  
**Execution:** NINE new original mathematical Lean source files plus small targeted source repairs, on the EXISTING `codex/wentworth-branch`, with `[skip ci]` commits. No Lean/lake compilation, no GitHub Actions, no kernel elaboration, no new branch/merge. ALL results are **UNCOMPILED SOURCE CANDIDATES**; static source inspection is not a proof audit.

### Exact first-leaf bisection

The seventh round had constructed the actual original noncentral sewn complex 2D family, original central marked-point Quot, a real unpunctured extended point carrier/final gluing topology and a local `Ω={(z,w): |z|<exp(b_plus), |w|<exp(b_minus), |zw|<exp(2a0)}`, with parameter t=zw. The node-local attachment was SOURCE-LEVEL continuous and injective, and its WHOLE image was open. But this is NOT equivalent to a topological embedding: images of **ARBITRARY OPEN subsets U⊂Ω** had not yet been proved open.

The current iteration fills that specific topological gap at SOURCE LEVEL, using three independent real original-topology tests:

**1. Arbitrary central original two-axis open slices, not merely one fixed marked disk.** For ambient open W⊂Ω define W_plus={z|(z,0)∈W} and W_minus={w|(0,w)∈W}. These are open complex sets, lie in the EXISTING true original marked chart targets, and their inverse-chart images are OPEN subsets of the two actual FULL old projective complex-fibre curves. In the primitive ORIGINAL central marked-point Quot, their union is SATURATED under the only cross-component identification: the original two marked centers. Both center-slice membership predicates are shown equivalent to (0,0)∈W. Therefore the quotient image of ANY such W is open (explicit preimages on both true old curves).

**2. Exact REAL t=0 image identity.** The previous local attachment chooses the original plus marked branch on w=0, the original minus branch on z=0,w!=0, and both mark the SAME old central node at the origin. Prove for any W⊂Ω that the central-component image of the ACTUAL node-local attachment is EXACTLY the axis-slice quotient OPEN set from (1), not merely contained therein.

**3. Arbitrary local U final-topology open-image theorem.** Every open U of the ACTUAL subtype Ω is represented by a true open W⊂ℂ² with W⊆Ω. The image under the old noncentral-family preimage is the image of U∩{zw!=0} under the already proved TRUE old noncentral model-to-joint-neck OPEN EMBEDDING; hence open. Its central Quot preimage is exactly the open axis-slice union in (1)-(2). Its Ω preimage is exactly U, by the earlier real local injection. Apply the existing FINAL topology's three summand openness tests: the REAL `centralLocalIntoExtended` map takes EVERY local open U to an OPEN extended-family set. Together with original continuity/injectivity, it is a genuine SOURCE-CANDIDATE `IsOpenEmbedding` across t=0.

**4. Construct an ACTUAL original global central node chart.** Form `OpenPartialHomeomorph P.ExtendedPoints (ℂ×ℂ)` from the real original local open embedding and genuine open coordinate subtype Ω. Its SOURCE is EXACTLY the physical local smoothing image; its TARGET is Ω, and it returns exactly (z,w) at each real old sewn extended point. The original marked node maps to (0,0). On the entire chart target, the TRUE extended family parameter is precisely `t=z*w`, JOINTLY COMPLEX ANALYTIC including zero. This is a **LOCAL** analytic chart, not yet a complete global analytic family.

### The immediate next mathematical gap, and additional iteration work

After (1)-(4), the first remaining leaf is no longer the node chart itself but its gluing to the two ORIGINAL fixed exterior products across t=0. We made independent source progress:

**5. Full original complex base disk and two unchanged extended exterior core POINT MAPS.** Define the original UNPUNCTURED complex disk `FullParameter`, plus the two actual old curve products `FullParameter×originalExteriorOpen_±`. Map each original point to its PREVIOUS real old sewn class for t!=0 and to the SAME old original full-curve central Quot class for t=0. Prove literal old restriction, central restriction and complex parameter preservation. No new source curves or reselected charts.

**6. Exact extended three-way coverage.** For t!=0 use the previously proved original fixed-plus/fixed-minus/joint-neck cover; these same old components are included in the FULL disk exterior maps and the central Ω image. At t=0, any original FULL compact curve point is either in its original fixed exterior or in its INITIAL marked closed disk R0. Because R0<exp(b), that disk lies inside the true original marked-node Ω neighborhood. Therefore the images of the TWO extended unchanged original fixed exterior maps PLUS the new actual Ω node chart cover EVERY extended point at all t, without missing annuli or central curve points. **This is SET COVERAGE; the extended old-core maps are not yet proved open embeddings.**

**7. ORIGINAL D* family embeds openly in the extension.** For an ARBITRARY old noncentral-family open U, the final-topology old preimage of its image is U, central Quot preimage EMPTY, and Ω preimage is the actual preimage of U under the OLD noncentral node-to-original joint-neck continuous comparison on `zw!=0`, hence OPEN. Therefore the literal old `oldIntoExtended` is SOURCE-LEVEL `IsOpenEmbedding`. The old complex 2D original chosen relative atlas lifts unchanged through that open embedding, with exactly its previous analytic transitions on every old-to-old overlap.

**8. Exact analytic comparison of the actual NEW node chart and actual OLD lifted joint neck chart.** On the true full partial-homeomorphism overlap source, extract the SAME original actual sewn node-local point and its old original joint neck image. The new node→old neck transition is exactly `(z,w)↦(zw,z)`; in the other direction `(t,z)↦(z,t/z)`, and the denominator z!=0 is deduced from the real old neck source. Both transition maps are source-level jointly complex analytic on their ENTIRE genuine sources. The old original relative core charts are not rebuilt.

### New source modules (9), all `RequestProject/Archimedean/*.lean`

1. `WentworthPlumbingOriginalCentralArbitraryAxisSlicesOpen.lean` — true arbitrary central complex-axis open sets, original marked-chart inverse OPEN images, exact node-center saturation, open original central Quot slices.
2. `WentworthPlumbingOriginalCentralZeroAxisImageEquality.lean` — identifies ACTUAL t=0 local node image for arbitrary W with those same original central Quot axis slices, including minus branch at origin.
3. `WentworthPlumbingOriginalCentralArbitraryLocalOpenEmbedding.lean` — THREE actual final-topology tests for ANY U-open local node set, full `IsOpenMap`, derived `IsOpenEmbedding`.
4. `WentworthPlumbingOriginalCentralNodeOpenChart.lean` — genuine extended total ↔ ℂ² `OpenPartialHomeomorph` on original Ω, exact source/target, node center and t=zw joint analytic projection.
5. `WentworthPlumbingOriginalCentralExtendedFixedCoreSource.lean` — REAL full complex base disk with two original fixed compact projective curve exterior product point maps through t=0, source-level parameter and old/central restrictions.
6. `WentworthPlumbingOriginalCentralExtendedCoreNodeCover.lean` — exhaustive actual three-region cover of the entire real original unpunctured extended family by those two original full-disk core maps plus Ω node local image.
7. `WentworthPlumbingOriginalCentralOldFamilyOpenEmbedding.lean` — original real sewn D* total as OPEN subset of extended topology; arbitrary old open U preimages checked in three original summands.
8. `WentworthPlumbingOriginalCentralOldAtlasLift.lean` — LIFT previously established original D* relative charted-space charts into extended total space by real open embedding; all old-to-old chart transitions unchanged and jointly analytic.
9. `WentworthPlumbingOriginalCentralOldNeckAnalyticOverlap.lean` — WHOLE-source actual new-node ↔ old-lifted-neck chart comparisons, `(z,w)↦(zw,z)` and `(t,z)↦(z,t/z)`, both jointly analytic on original physical overlap.

Targeted source-only repairs adjusted central marked quotient image witness orientation, explicit original open chart target calculation, local nonzero coordinate set membership and old sewn neck equality transport. No Lean compilation was used to validate any of these corrections.

**GitHub read-back:** all 9 new Lean files verified present in the same branch, totaling approximately 80,610 characters; static declaration-line scan found ZERO instances of `sorry`, `admit`, or `axiom` in them. This does **NOT** certify Lean elaboration, the correctness of all tactic invocations or the absence of axioms in imported dependencies. The entire G1C pipeline remains uncompiled at the user's instruction.

### CURRENT ordered remaining gaps after the eighth iteration

- **G1C-3E2b — FIRST OPEN MATHEMATICAL LEAF:** prove that the two literal ORIGINAL extended old-curve fixed-exterior products over the FULL disk `D` are OPEN EMBEDDINGS into the REAL extended final topology on every original point, not just over D*. Bisection: arbitrary full-core source-open U; preimages in (i) old t!=0 family via old proven fixed-core open embedding, (ii) the old central marked Quot via original fixed-exterior opens avoiding the marked centers, (iii) the true local Ω chart via the ACTUAL old plus/minus marked coordinates. Then lift original old chosen charts as genuine ℂ² local charts on these opens and prove the mixed relative core↔central `zw=t` transitions analytically compatible through t=0, rather than assuming them.
- **G1C-3E2c:** construct/verify full global complex-analytic extended total atlas and sheaf, central analytic nodal stalk `ℂ{z,w}/(zw)` and normalization comparison to the ORIGINAL two marked curves. Existing Mumford `NodeRing` only proves a polynomial presentation, NOT a convergent analytic local-ring theorem.
- **G1C-3E3:** prove actual properness/flatness of the original extended `t=0` family; previous compact-preimage theorem is only for the punctured base.
- **G1C-3F:** verify each old fixed-t compact sewn fibre's previous quotient topology and analytic atlas equal those INDUCED from the genuine extended total family, not merely continuously map into it.
- **G1C-4:** original globally matched Arakelov harmonic Dirichlet source, metric-correct outward normal, H¹ boundary domain and actual sewn Neumann jump.
- **G2:** genuine physical primed jump determinant, relative zeta/Fredholm and limiting 1/2.
- **G3:** actual BFK gluing and shrinking disk determinant/zero-mode normalization.
- **G4:** real original Fay/period/prime-form/Arakelov measure and Polyakov–Alvarez anomaly.
- **G5:** original Faltings delta, genus-one anchor and unconditional bosonization coefficient.

**Next iteration should begin with the original FULL-DISK fixed-core open embedding; do not re-prove local Ω node open embedding or the original D* Fourier machinery.**


## Ninth G1C iteration — 2026-10-12: corrected topology and BOTH original full-disk relative core open embeddings

**Starting existing original Wentworth branch HEAD:** `3153818c2c1a6e4ad3da5d639b75f0bb18032106`.  
**Last mathematical source HEAD before logging:** `3f37f799a9ba653ed6275d2a1829245c7da76a2c`.  
**Execution:** 15 NEW Lean source files on the EXISTING `codex/wentworth-branch` plus targeted source repairs. No Lean/lake build, no Actions/CI, no new branch, no axiom audit. All theorem declarations remain **UNCOMPILED SOURCE CANDIDATES**; static proof-hole checking is not kernel certification.

### Most important NEW AUDIT FINDING — the prior three-source topology cannot justify global continuity

The previous source defined `extendedTotalTopology` as the FINAL topology induced only from the OLD original noncentral t-family, the entire original central marked-curve Quot, and the analytic local smoothing Ω with `t=zw`. The two full unpunctured products `D×(C_±\setminus initialClosedDisk(R0))` were NOT gluing sources. Consequently the previous final topology did not impose continuity of original unchanged curve points `(t,p)` through t=0 AWAY FROM the node region Ω. It admits central-only open neighborhoods disjoint from Ω: for any central original Quot-open U avoiding the genuine original marked node neighborhood, `centralIntoExtended '' U` is OPEN under the OLD three-source final topology, with preimages EMPTY, U, EMPTY. Its preimage under an original full-disk core map consists only of t=0 points `{(t,p): t=0,centralPlus/Minus(p)∈U}`. The source proves those exact OPEN and preimage identities, demonstrating the missing relative-t gluing condition. A NONEMPTY such U meeting the old fixed exterior exhibits the ordinary continuity obstruction; no unconditional nonemptiness is asserted without old original chart geometry.

**Therefore the previous three-source t=0 total topology and any `IsOpenEmbedding`/analytic chart theorems specifically stated in that topology are HISTORICAL SOURCE CANDIDATES and MUST NOT be relabelled as results for the intended proper smoothing family.** This is a mathematical bisection correction, not merely a Lean elaboration concern.

### A. Repair: genuine five-piece relative t=0 topology

`WentworthPlumbingOriginalCentralTopologyWithCores.lean` builds a NEW final topology `P.extendedTotalTopologyWithCores` on the SAME real original point carrier, generated simultaneously by these FIVE actual original geometry maps:

- real ORIGINAL old noncentral full sewn t-family with previously constructed complex two-dimensional atlas;
- REAL original central marked Quot of the TWO unchanged FULL projective compact complex curves;
- REAL analytic local Ω⊂ℂ² with physical parameter `t=zw`, attached to the same original marked points and old neck;
- ORIGINAL positive fixed exterior product over the FULL complex parameter disk, including t=0;
- independently ORIGINAL negative fixed exterior product over that SAME full disk, including t=0.

The new source proves surjectivity of the actual physical five-piece gluing, continuity of ALL FIVE maps by the correct final topology, and continuity of the SAME original `extendedParameter` across all pieces (`t`, 0, `zw`, `t`, `t`). This topology removes the absent *relative t-continuity* condition, but the former three-source open-embedding results cannot simply be reused in this potentially coarser topology.

`WentworthPlumbingOriginalCentralLegacyTopologyObstruction.lean` records the precise conditional old-topology mismatch as actual source theorems instead of burying it in prose.

### B. Independent no-collapse of BOTH original full-disk core maps

`WentworthPlumbingOriginalCentralExtendedCoreNoCollapse.lean` proves the actual positive and negative extended full-disk original projective-curve maps injective for every t including t=0. Equality in the real sewn total point carrier forces the SAME old complex t. For t!=0, real earlier original fixed-curve sewing no-collapse recovers the curve point; at t=0, the original central marked Quot's plus and minus injections recover it. No abstract core family injectivity is assumed.

### C. The five exact OPEN preimage tests for arbitrary original positive/negative fixed-core opens

**OLD noncentral family:** `WentworthPlumbingOriginalCentralExtendedCoreOldOpenSlices.lean` identifies EXACTLY the old preimage of the arbitrary full-disk core image U with the image of the D*→D restriction of U under the ORIGINAL fixed-curve noncentral core open embedding. It proves this restriction is OPEN, for both original signs.

**OLD central marked Quot:** `WentworthPlumbingOriginalCentralFixedExteriorQuotOpens.lean` proves the two original marked centers lie inside the initial original closed disks, NOT in their fixed exteriors. An arbitrary open old positive/negative fixed exterior slice consequently has an OPEN image in the TRUE original central Quot: the same-side preimage is the original open slice, the opposite-side preimage is EMPTY. The t=0 slices of arbitrary full-disk core U are open original curve exterior subsets, and their ACTUAL central component preimages are EXACTLY those marked-avoiding central quotient images.

**TRUE node Ω:** `WentworthPlumbingOriginalCentralNodeFullCoreOverlapCoordinates.lean` constructs two ACTUAL OPEN original annular domains `Ω_plus={|z|>R0}`, `Ω_minus={|w|>R0}`, with real continuous same-curve coordinate maps
`(z,w)↦(t=zw,oldPlusMarkedChart.symm z)` and `(z,w)↦(t=zw,oldMinusMarkedChart.symm w)`. Both mapped original old curve points are shown to belong to the ACTUAL fixed exterior (from old marked inverse right-inverse and the original disk inequality). The maps are jointly continuous in both complex coordinates and preserve the SAME true t.

Then `WentworthPlumbingOriginalCentralNodePlusCoreSamePoint.lean` and `...MinusCoreSamePoint.lean` prove the literal SAME EXTENDED SEWN POINT identity between those full-core coordinates and the existing node attachment, INCLUDING t=0 on the true old marked positive/negative branches. At t!=0 they use the actual original balanced plus OUTER and minus INNER real sewing and unchanged compact curve point in the real old fixed ambient product.

`WentworthPlumbingOriginalCentralNodePlusCoreOverlapIff.lean` and `...MinusCoreOverlapIff.lean` prove the converse geometric inclusion on the WHOLE REAL overlap: equality of an arbitrary original core image and Ω node image forces `|z|>R0` on the plus side or `|w|>R0` on the minus side, with the core point LITERALLY the given (zw,oldMarkedChart.symm) coordinate. This includes exact central old Quot cross-component exclusion.

`WentworthPlumbingOriginalCentralExtendedPlusCoreNodeAndQuotOpens.lean` and `...MinusCoreNodeAndQuotOpens.lean` then identify the node preimage of arbitrary full-core U with the image of the OPEN subtype `Ω_plus` or `Ω_minus` of the continuous old marked inverse-coordinate pullback of U, hence show it OPEN in Ω. They also prove the old central Quot component test.

**OWN/opposite original fullcore pieces:** `WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding.lean` proves that the full-disk original plus and minus exterior images are disjoint for ALL t: old real opposite fixed cores disjoint at t!=0, old central Quot cross-curve equal only at marked centers which are NOT in fixed exteriors. For arbitrary U, the same-core preimage is U by actual injectivity; the opposite-core preimage is EMPTY.

**MAIN REPAIRED SOURCE-LEVEL ENDPOINT:** `WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding.lean` and `...MinusCoreOpenEmbedding.lean` check ALL FIVE original gluing source preimages for ANY full-core OPEN U. Combining corrected-topology continuity, original no-collapse injection and five-source openness yields genuine Lean theorem DECLARATION candidates
`extendedPlusCore_isOpenEmbedding_repaired` and
`extendedMinusCore_isOpenEmbedding_repaired`.
These are SOURCE-ONLY, UNCOMPILED, not kernel-certified.

### D. Lift the UNCHANGED original chosen compact-curve holomorphic charts over t=0

`WentworthPlumbingOriginalCentralExtendedCoreChartsRepaired.lean` constructs actual `OpenPartialHomeomorph P.ExtendedPoints (ℂ×ℂ)` from both full-disk original core product open embeddings in the REPAIRED topology, with the actual complex parameter t as first coordinate and the SAME pre-existing chosen old original projective complex curve chart at the anchor as second coordinate. The chart source contains every old original fixed-core anchor, including points in the REAL central t=0 full curves outside their initial marked disks. Exact coordinate evaluation `(t,u)` is source-proved for both signs. Neither old curves, their chosen coordinates nor the smoothing parameter were replaced.

### Current remaining mathematical gap list after ninth bisection

1. **G1C-3E1-REPAIRED — FIRST STILL OPEN:** reprove the TRUE analytic local node map `centralLocalIntoExtended` is OPEN ON ARBITRARY Ω-opens in the corrected five-source topology. The first THREE old gluing preimages (old nonzero family, old central marked Quot, local Ω) were source-proved in the earlier legacy topology; TWO additional full-disk original-core preimages must now be checked. Use the WHOLE-SOURCE `Ω_plus↔originalPlusFullCore`, `Ω_minus↔originalMinusFullCore` exact overlap iff above. For Ω-open V the full-core preimage is the image of V restricted to `Ω_plus` or `Ω_minus` under the original local node→fullcore map. **Prove that those maps are OPEN EMBEDDINGS onto their true original marked annular images** (equivalently construct the jointly continuous inverse `(t,p)↦(z=oldMarkedChart(p), w=t/z)` and its negative analogue `(t,q)↦(z=t/w,w=oldMarkedChart(q))`). Then all five preimages are open and `centralLocalIntoExtended_isOpenEmbedding_repaired` follows. The prior `centralExtendedNodeOpenChart` uses LEGACY topology and is NOT the resulting repaired node chart.
2. **G1C-3E2a-REPAIRED:** similarly reverify that the literal original old D* sewn family is OPEN EMBEDDED in the new corrected topology, by testing arbitrary old opens against BOTH new fullcore maps. Only then lift the old chosen core/neck atlas and original noncentral projection into the repaired total topology; prior old `IsOpenEmbedding` was for the legacy topology.
3. **G1C-3E2c:** with both repaired old core charts and repaired central node chart, assemble ONE globally source-covering `ChartedSpace ℂ²`, prove SAME original relative mixed core↔node analytic transitions on EVERY real overlap, and build `IsManifold` for the intended unpunctured total-space topology.
4. **G1C-3D3:** identify the genuine central t=0 analytic local ring with `ℂ{z,w}/(zw)`, not simply the already source-built Mumford polynomial nodal algebra, and show the two old projective marked curves are its analytic normalization branches.
5. **G1C-3E3:** prove Hausdorffness, properness of the entire extended smoothing across zero, and relative flatness; prior compact-preimage topology theorem is only over D*.
6. **G1C-3F:** identify the old individually formalized compact analytic t-fibres with the fibres topologically and analytically induced by the SAME repaired relative atlas.
7. **G1C-4:** actual metric-dependent global harmonic Dirichlet solution, physical H¹ boundary traces and matched outward Neumann jump with precise original Arakelov/conformal factors.
8. **G2:** actual original primed jump zeta/Fredholm determinant and shrinking normalized 1/2.
9. **G3:** genuine original BFK/gluing/disk determinant and zero-mode/length constants.
10. **G4:** actual original normalized Fay/period/prime-form/Arakelov, Polyakov–Alvarez anomaly.
11. **G5:** original Faltings delta, genus-one anchor and unconditioned Wentworth bosonization coefficient.

**Certifiability boundary:** all NEW original Lean theorem results, old and repaired, are **SOURCE CANDIDATES ONLY**. No compilation, local Lean kernel acceptance, CI/Actions, or recursive axiom audit was performed. Source may contain elaboration or import errors. Static absence of `sorry` is not a proof. Never mark this as a completed globally proper holomorphic smoothing while the repaired Ω chart, total atlas, local analytic stalk and global properness remain open.

**Next iteration first leaf:** prove the original `Ω_plus` and `Ω_minus` node-to-fullcore coordinate maps are OPEN EMBEDDINGS/homeomorphisms onto the TRUE old marked annular subset of each fullcore, then recover the entire node-local open embedding in the CORRECTED five-source total topology. Do not reprove the old fixed-t Fourier or duplicate Mumford algebra.


## Tenth G1C iteration — 2026-10-12: repaired node/core homeomorphisms, full original analytic t-family atlas, compact central fibre

**Starting original existing Wentworth branch HEAD:** `bd3626a7a5a1eba5c4a73d0d61e85e2e620539cc`.  
**Source milestone HEAD before this log:** `c91c9b7dca7541725613ed67dbcddce65fb03409`.  
**Execution / verification policy:** 17 NEW `.lean` modules committed on the SAME `codex/wentworth-branch`, with `[skip ci]`. All 17 source files READ BACK from GitHub, zero static declaration lines starting `sorry`, `admit`, or `axiom`; NO Lean/lake compilation, CI/Actions, kernel elaboration, dependency/axiom audit or branch creation. **This round's results are SOURCE CANDIDATES, not Lean-certified.** Source-level statements can still fail elaboration or mathematical audit.

### Starting precise FIRST gap and bisection result

The previous ninth iteration repaired a mathematical defect in the unpunctured family topology: the old three-source final topology had OMITTED both original compact-curve fixed exteriors varying jointly through complex t=0. The corrected `P.extendedTotalTopologyWithCores` now uses FIVE genuine original inputs: old sewn D* family, original two-full-curve central marked Quot, true analytic node Ω with t=zw, and BOTH original fixed compact projective curve exterior families across the full complex parameter disk.

Both original full-disk curve cores already had source-level `IsOpenEmbedding` theorems in this corrected topology, BUT the old Ω node open embedding and old D* inclusion were still proved ONLY FOR THE LEGACY topology. The missing first mathematical leaf was to show their images of EVERY open source subset satisfy the TWO additional full-core preimage tests.

**This round closes those two genuine mathematical gluing gates at SOURCE-CANDIDATE level, then continues all the way through a full analytic atlas.**

### A. The two previously missing ORIGINAL annular local-coordinate HOMEOMORPHISMS

For the unchanged initial original marked radius R0=exp(a0):

**Positive node-to-core overlap:** the node domain `Ω_plus={ (z,w)∈Ω: |z|>R0 }` maps to the SAME original full-disk positive curve exterior via `(z,w)↦(t=zw, oldPlusMarkedChart.symm z)`. The actual positive core image is characterized explicitly as original points `(t,p)` in the TRUE old marked chart source, with `|oldPlusMarkedChart(p)|<exp(b_plus)` and `|t|<|oldPlusMarkedChart(p)|*exp(b_minus)`. This subset is OPEN in the ACTUAL old compact-curve product topology, not just in the model ℂ², by `ContinuousOn` of the real original marked chart on its genuine source. Its inverse is exactly `(t,p)↦(z=oldPlusMarkedChart(p),w=t/z)`. Both maps are jointly CONTINUOUS; the two compositions are the identity by old marked chart inverse and complex division laws, including at complex t=0. Hence the real ORIGINAL positive annular map is `IsOpenEmbedding` onto its proved OPEN image.

**Negative node-to-core overlap:** an INDEPENDENT original-curve proof uses `Ω_minus={ (z,w): |w|>R0 }`, coordinate `(z,w)↦(t=zw,oldMinusMarkedChart.symm w)` and inverse `(t,q)↦(z=t/w,w=oldMinusMarkedChart(q))`. Its image is OPEN with exact negative marked inequalities `|w|<exp(b_minus)`, `|t|<|w|*exp(b_plus)`. Both original coordinate maps and inverse are continuous and true original negative compact curve chart laws give two-sided identity. The two original curves are never falsely identified as isomorphic.

### B. REPAIRED true node Ω and old D* open embeddings in ONE corrected topology

For an arbitrary Ω-open U, its image along the true local `centralLocalIntoExtended` has FIVE preimage tests:
(1) the old original D* sewn family: open by old proven physical noncentral neck map;
(2) the actual central marked Quot: open by exact real two original marked-axis slice saturation;
(3) Ω itself: U by literal true local node injectivity;
(4) original full-disk POSITIVE curve core: the OPEN image of `U∩Ω_plus` under the new TRUE positive annular `IsOpenEmbedding`;
(5) original full-disk NEGATIVE curve core: the OPEN image of `U∩Ω_minus` under the separately TRUE negative annular `IsOpenEmbedding`.
Thus the actual local zw=t attachment maps EVERY open U to an OPEN corrected-family set. Combining with its new corrected-topology CONTINUITY and old actual physical INJECTION gives `centralLocalIntoExtended_isOpenEmbedding_repaired`. From that, construct a NEW REAL `centralExtendedNodeOpenChart_repaired : OpenPartialHomeomorph ExtendedPoints (ℂ×ℂ)` on the true local image with target Ω, actual node (0,0), and complex parameter t=zw jointly holomorphic on the WHOLE open coordinate target. **The former legacy-topology node chart is NOT silently reused.**

For an arbitrary old D* family open U, the TWO EXTRA full-disk source preimages are precisely the OPEN nonzero-parameter subsets of the old fixed plus/minus original projective-curve cores whose genuine old sewn points lie in U. The literal fullcore→oldcore maps on t!=0 are continuous and their source is OPEN in the full disk. Together with the three old source tests this proves `oldIntoExtended_isOpenEmbedding_repaired`. The entire original old noncentral relative chosen atlas is then LIFTED unchanged into this corrected topology, with all prior old-to-old holomorphic chart transitions and both original old joint neck ↔ NEW repaired local node analytic comparisons on complete real sewn overlaps.

### C. GLOBAL analytic ℂ² family and all NINE ordered chart transitions

The existing old original full-disk fixed curve core `OpenPartialHomeomorph` charts from the previous iteration are constructed through their TRUE repaired positive/negative core `IsOpenEmbedding` maps and return literal `(t,oldOriginalChosenCoordinate(p))` at every old projective curve point, including at central t=0.

An explicit source `originalExtendedChartAt_repaired` selects for every ACTUAL original extended sewn-family point one of the genuine repaired node, original full-disk positive chosen core, or original full-disk negative chosen core charts; the prior real original three-region cover proves a source-containing chart exists EVERYWHERE, including all points of both full central original compact curves. This constructs `originalExtendedChartedSpace_repaired : ChartedSpace (ℂ×ℂ) ExtendedPoints`, not a supplied analytic-family axiom.

**Nine ordered actual chart transition cases** are source-level discharged:
1. node→node: SAME node chart, identity;
2. positive→positive: old original chosen-to-chosen holomorphic coordinate times t identity, lifted through the repaired core embedding;
3. negative→negative: separately original negative chosen-to-chosen analytic coordinate times t identity;
4. positive→negative and 5. negative→positive: empty source because the two ORIGINAL full-disk fixed exteriors are disjoint even at t=0;
6. positive→node and 7. negative→node: on the COMPLETE real sewn partial-homeomorphism source, extract actual original old compact curve point and actual node local point witnesses, use the true old core/node overlap `|z|>R0` / `|w|>R0`. Both actual transition maps equal respectively
```
(t,u) ↦ (F_plus(u), t/F_plus(u))
(t,u) ↦ (t/F_minus(u), F_minus(u))
```
where F_plus/minus are independently ORIGINAL holomorphic chosen→marked transitions; nonzero denominators follow from the actual original annular overlap;
8. node→positive and 9. node→negative: inverse partial-homeomorphism law and holomorphic original marked→chosen inverses prove the ACTUAL two-variable reverse transition on its entire real source:
```
(z,w) ↦ (zw, F_plus.symm(z))
(z,w) ↦ (zw, F_minus.symm(w)).
```
The reverse claims are NOT inferred merely from continuity: separate generic exact `Set.EqOn` source comparisons produce their analytic formulas on complete transition targets.

The nine cases assemble into `originalExtendedRelativeChartFamily_analytic_repaired` and a SOURCE-LEVEL `IsManifold (modelWithCornersSelf ℂ (ℂ×ℂ)) ω ExtendedPoints` in the **CORRECTED five-source topology**. A further source proves the original `extendedParameter : ExtendedPoints→ℂ` is jointly holomorphic in EVERY selected relative chart, with EXACT formula t on both old core charts and t=zw on the central node chart. This does not claim flatness, total Hausdorffness or global properness.

### D. First new properness producer: the complete original central fibre

The old original `P.CentralPoints` is the compact marked Quot of the TWO FULL unchanged original projective compact complex curves, source-proved earlier. The tenth round shows in the CORRECTED extended family that
```
{x : ExtendedPoints | extendedParameter(x)=0}
   = range(centralIntoExtended)
```
EXACTLY, because every old nonzero original sewn point has t≠0 and all old central Quot points have t=0. This zero fibre is **CLOSED** by continuity of the TRUE repaired parameter map and **COMPACT** as continuous image of the old compact central Quot. The real family is also surjective onto the full allowed original complex parameter disk: physical old sewn points realize all nonzero t and the original marked central node realizes t=0.

**Not yet proven:** compact preimages for arbitrary compact base sets which accumulate at 0 (this is actual global properness), total T2/Hausdorffness, the exact analytic node ring, flatness or fibrewise atlas comparison.

### New source files, 17, in mathematical dependency order

All under `RequestProject/Archimedean/`:

1. `WentworthPlumbingOriginalCentralNodePlusCoreOverlapHomeomorph.lean` — positive old marked annular image OPEN, genuine reciprocal t/z continuous inverse, actual `Homeomorph` and `IsOpenEmbedding`.
2. `WentworthPlumbingOriginalCentralNodeMinusCoreOverlapHomeomorph.lean` — independent negative old marked annular image OPEN, genuine t/w inverse and original projective curve `IsOpenEmbedding`.
3. `WentworthPlumbingOriginalCentralNodeOpenEmbeddingRepaired.lean` — all five original geometric preimages for arbitrary Ω-open U, corrected real node map `IsOpenEmbedding`.
4. `WentworthPlumbingOriginalCentralNodeOpenChartRepaired.lean` — actual corrected global node partial chart to ℂ² with t=zw jointly analytic and central node point (0,0).
5. `WentworthPlumbingOriginalCentralOldFamilyCoreTestsRepaired.lean` — actual plus/minus full-disk source preimages of arbitrary old D* open U and continuity of their true oldcore restriction.
6. `WentworthPlumbingOriginalCentralOldFamilyOpenEmbeddingRepaired.lean` — rederives original noncentral D* total family OPEN EMBEDDING in FIVE-source topology, not historical three-source topology.
7. `WentworthPlumbingOriginalCentralOldAtlasLiftRepaired.lean` — imports prior REAL old two-complex-dimensional analytic atlas through corrected open embedding; old chart transition equality on whole source.
8. `WentworthPlumbingOriginalCentralOldNeckAnalyticOverlapRepaired.lean` — BOTH directions of original old physical joint neck↔new real corrected node chart holomorphic comparisons.
9. `WentworthPlumbingOriginalCentralFullCoreSameSideAnalyticRepaired.lean` — original full-disk plus-plus and minus-minus relative chosen-chart analytic transitions inherited from old curves.
10. `WentworthPlumbingOriginalCentralFullCoreOppositeAnalyticRepaired.lean` — old full-disk positive/negative chosen-core images disjoint; source-empty opposite transitions both analytic.
11. `WentworthPlumbingOriginalCentralExtendedGlobalChartedSpaceRepaired.lean` — global source-selected actual real original plus/minus/node `ChartedSpace (ℂ×ℂ)`, source coverage even at t=0.
12. `WentworthPlumbingOriginalCentralFullCoreNodeTransitionWitnessesRepaired.lean` — actual old curve point and original node point extraction on EVERY real full-core→node transition source, both signs.
13. `WentworthPlumbingOriginalCentralFullCoreToNodeAnalyticRepaired.lean` — plus and minus original chosen-core→node TWO-variable holomorphic transition source equations and analyticity, including t=0.
14. `WentworthPlumbingOriginalCentralNodeToFullCoreAnalyticRepaired.lean` — full-source complex analytic inverse comparisons for BOTH old original node→chosen core transitions.
15. `WentworthPlumbingOriginalCentralExtendedGlobalIsManifoldRepaired.lean` — all nine real original relative chart cases and global source-level complex C^ω dimension-two `IsManifold` on the REPAIRED topology.
16. `WentworthPlumbingOriginalCentralExtendedProjectionHolomorphicRepaired.lean` — actual parameter projection holomorphic on EVERY source-selected chart, with exact first-coordinate/core and zw/node identities.
17. `WentworthPlumbingOriginalCentralCompactClosedFibreRepaired.lean` — actual central fibre = entire old two-original-curve compact marked Quot, CLOSED, COMPACT, and every allowed complex t attained.

All 17 `.lean` files were READ BACK directly from the EXISTING GitHub branch; static declaration-line search found no `sorry`, `admit`, or `axiom`. This is **NOT** proof of Lean elaboration, imported dependency soundness or kernel acceptance. The entire tenth-round result remains SOURCE-CANDIDATE until compilation is permitted.

### UPDATED remaining gap list, after tenth bisection

1. **G1C-3E3a — FIRST MATHEMATICAL GAP: total HAUSDORFFNESS / PROPERNESS across t=0.** The central original fibre itself is now source-proved CLOSED and COMPACT and the old t!=0 family has separate compact-preimage properness. Neither proves global compact preimages over parameter sets ACCUMULATING at zero or total-space Hausdorffness. Construct ONE real original globally parameter-dependent compact raw source over the FULL disk, using the SAME two original compact projective curves and the moving real balanced cut radius with radius0 at central t=0. Prove this raw carrier CLOSED in the fixed full disk×(original curve sum), its real sewn image covers the full actual corrected extended carrier, and the full sewing map is jointly CONTINUOUS across zero in ALL the corrected original node/core charts. Then deduce compact-preimage properness for every compact K⊂D (including zero) and T2 separation by the actual corrected atlas plus compactness/seam equivalence. Do not infer properness from separate individual compact fibres.
2. **G1C-3D3 — OPEN:** identify analytic local ring on the genuine original central fibre with CONVERGENT germs `ℂ{z,w}/(zw)`, and normalize its branches analytically using the unchanged old original marked curve charts. Existing Mumford polynomial `NodeRing ℂ 0` is only algebraic input and does not by itself prove the convergent germ.
3. **G1C-3E3b — OPEN:** relative flatness/semistability and source-level submersion off the old marked node for the REAL original holomorphic projection with local model zw=t. Establish proper holomorphic morphism after (1), and additional stability/genus requirements if Wentworth uses stable curves.
4. **G1C-3F — OPEN:** establish exact equality of old fixed-t compact sewn quotient topology and analytic atlas with the induced fibres of the corrected full complex t-family; old fixed-t source results must be compared, not only separately cited.
5. **G1C-4 — OPEN:** actual original global harmonic Dirichlet solution and physical outward Neumann jump on the full sewn curves with matched H¹ trace/core and original Arakelov/conformal factor. No isolated exterior DtN source should be mistaken for this global physical identification.
6. **G2 — OPEN:** true original primed Neumann jump spectral determinant, trace-class/relative-zeta framework and limiting normalized 1/2.
7. **G3 — OPEN:** original global BFK/disk analytic determinant gluing, proper metric, boundary length and zero-mode constants.
8. **G4 — OPEN:** original A-normalized Fay/period/prime-form/Arakelov asymptotics and Polyakov–Alvarez anomaly on SAME actual extended family.
9. **G5 — OPEN:** actual Faltings delta and genus-one reference, unconditioned Wentworth bosonization coefficient.

**Next bisection:** Construct the globally compact original FULL-disk varying-cut RAW carrier (t=0 uses TWO UNCUT original compact curves), and prove continuity of its image in the corrected five-source family through the real central node/core neighborhoods. Start from the same fixed original projective compact curves, never a detached abstract local annulus or freely supplied proper map.

**No-compilation rule remains active.** All source-candidate statuses remain explicitly distinct from proof kernel verification.


## Eleventh G1C iteration — 2026-10-12: ONE compact original full-disk raw family; exact physical sewing and reciprocal node limit

**Starting existing original Wentworth branch HEAD:** `63df47ef2b6f64066088d4ca4bea180c3c908f46`.  
**Latest mathematical/source correction head before writing permanent logs:** `b6a1d4a8dd8bf996b12984b65396f94867784108`.  
**Execution:** NINE new original Lean source modules committed to the SAME `codex/wentworth-branch`, no new branch, no Lean/lake compilation or GitHub Actions/CI, no recursive axiom audit. All NINE new modules read back directly from GitHub. Static declaration-line scan found ZERO literal `sorry`, `admit`, or `axiom` (one false-positive occurrence in a comment was corrected). Every mathematical statement remains an **UNCOMPILED SOURCE CANDIDATE**, potentially containing Lean elaboration/API errors.

### Critical-path bisection at the starting gap

The previous tenth round had a SOURCE-CANDIDATE global two-complex-dimensional total atlas in the CORRECTED five-source original topology; a source-level holomorphic original parameter (t on unchanged original curve cores and zw on the node); and the complete original central t=0 marked Quot fibre CLOSED and COMPACT. Nevertheless the global compact-preimage assertion over parameter sets approaching zero did NOT follow from the old properness over D* or central compactness.

**Construct ONE GENUINE original full-disk RAW family first, not a family of isolated compact fibres:**

Use the exact unchanged two original smooth projective complex-fibre curves and the actual open full complex base `P.FullParameter`. In the fixed ambient original point product `D × (C_plus⊕C_minus)`, the deleted positive/negative old marked inner disks at any parameter t, INCLUDING ZERO, are characterized by
```
p ∈ originalMarkedChart.source
‖originalMarkedChart(p)‖ < balancedRadius t = sqrt(‖t‖).
```
The old existing general `movingDeleted_isOpen` theorem works without `t≠0`: the balanced radius is jointly continuous through zero, and the original marked chart is continuous on its true old projective curve source. Both original deleted disk subsets are therefore OPEN in the SAME fixed full ambient product; their complement `P.fullAllowedFixed` is CLOSED. Define `P.FullRawPoints` as its exact subtype, with induced topology. At t=0, balanced radius is ZERO and no original point can satisfy the strict deleted norm inequality, so BOTH FULL old original projective compact curves appear uncut. At t≠0, the full raw allowed condition is proved precisely equivalent to the earlier physical `(P.fibreData t ht).plus/minus.cutSet`, preserving the same moving seam circle and unchanged curve points. The raw source `P.FullRawPoints` is CLOSED EMBEDDED in that fixed full parameter×two-original-compact-curve ambient.

**Raw compactness for compact base K IN FULL disk, including t=0:** The two original projective complex-fibre point spaces have independently source-proved `CompactSpace`; their actual disjoint sum is compact. For any `IsCompact D` subset of the full parameter disk, `D × (OriginalPlusCurve⊕OriginalMinusCurve)` is COMPACT. Its inverse image along the above CLOSED EMBEDDING is COMPACT, giving the literal theorem candidate `P.fullRaw_compact_over D`. This is the first substantive full-disk compact-preimage source, not inferred from separate compact fibres.

### Actual physical original raw-to-sewn comparison

Construct `P.fullRawSewing : P.FullRawPoints → P.ExtendedPoints` using:
- **t≠0:** the PREVIOUS genuine original physically balanced `(P.fibreData t ht).CutGlued` class of the SAME allowed original projective curve point at the SAME t;
- **t=0:** the pre-existing primitive marked-point `P.CentralPoints` quotient of the SAME original full projective complex curves.

The map preserves the exact ORIGINAL complex smoothing parameter, literally restricts to the already source-built `P.totalSewingProjection` on the nonzero raw family, and to the old original two-curve central `Quot.mk` at zero. Both source carriers are covered and this full raw physical map is SURJECTIVE. This is a genuine physical seam map, NOT an abstract compact source selected to infer properness.

**Stratum bisection:** The old nonzero original moving-cut raw total space `P.TotalPreglued` is source-level HOMEOMORPHIC to the OPEN nonzero subset of `P.FullRawPoints`; both directions are explicitly the same original fixed complex point and t, continuous in the fixed ambient joint topology. The full raw sewing map is therefore CONTINUOUS on that entire open t≠0 stratum, through the old true continuous sewing quotient and repaired old open family inclusion. The closed t=0 raw stratum is separately HOMEOMORPHIC to the disjoint sum of BOTH FULL old original compact curves; sewing on it is exactly the old primitive marked Quot map followed by repaired central inclusion, so it is separately CONTINUOUS. **But these two statements alone DO NOT PROVE continuity at zero:** the central stratum is closed, the punctured stratum open but not closed, and seam circles approach the old marked node.

### The new quantitative shrinking-seam continuity theorem

The actual raw physical moving-cut inequality on BOTH original curves is precisely
```
r(t) = sqrt(‖t‖) ≤ ‖z‖  or ≤ ‖w‖
   ⇒ ‖t‖ ≤ ‖z‖² or ≤ ‖w‖².
```
When the marked coordinate is nonzero, the same point also satisfies `‖t/z‖ ≤ ‖z‖` or `‖t/w‖ ≤ ‖w‖`. If z or w is zero, the original raw cut inequality FORCES t=0.

Define the original physical retained wedge in ℂ²,
`W={(t,z):‖t‖≤‖z‖²}`, and extend the actual complex reciprocal by
`R(t,z)=t/z` for z≠0 and `R(t,0)=0`. It obeys the ORIGINAL plumbing identity `z*R(t,z)=t` throughout W. Uniformly `‖R(t,z)‖≤‖z‖`. As `(t,z)→(0,0)` within W, the original coordinate z→0, so squeeze plus the norm convergence criterion gives the actual FILTER-LEVEL theorem `ContinuousWithinAt R W (0,0)`. For z≠0, it agrees in an OPEN neighborhood with genuine ordinary complex division, so the source subsequently proves `ContinuousOn R W` throughout the ENTIRE physical wedge. These are the exact missing uniform t/z limits (and by substitution t/w on the negative curve), not heuristic radial convergence and not an isolated spectral-model annulus.

### EXACT conditional full sewn properness endpoint (one real remaining premise)

The full sewing map is already SURJECTIVE and parameter-preserving. Thus for ANY D⊂FullParameter,
```
{ y:ExtendedPoints | extendedParameter(y) ∈ val(D) }
  = fullRawSewing '' {x:FullRawPoints | x.val.1 ∈ D}.
```
Every RHS raw domain is COMPACT whenever D is COMPACT, by the actual full raw closed moving-cut construction. The precise theorem
`fullProjection_compactPreimage_of_continuousRaw`
derives compact preimages for all compact complex-plane subsets of the FULL admissible disk, INCLUDING subsets containing t=0, from ONE explicit premise `Continuous P.fullRawSewing`. **That premise is NOT YET PROVED globally; therefore no unconditional original sewn properness is claimed.** The gap is reduced to transport of the proven WEDGE reciprocal continuity through the ACTUAL original raw marked charts and checked core/node open relative charts, to yield continuous physical sewing across the shrinking seam.

### Actual new source modules (9) in dependency order

All under `RequestProject/Archimedean/`:

1. `WentworthPlumbingOriginalFullDiskRawClosedCompact.lean` — original full parameter×two fixed old curves, moving forbidden disk opens, allowed FULL raw CLOSED embedding, compact raw inverse images over arbitrary FULL base compact sets including zero.
2. `WentworthPlumbingOriginalFullDiskRawFibreComparison.lean` — exact nonzero full-raw allowed iff old physically moving `cutSet` (both signs), and central t=0 full raw fibre equals BOTH COMPLETE uncut original curves.
3. `WentworthPlumbingOriginalFullDiskRawSewing.lean` — literal parameter-preserving original full RAW→corrected sewn map, old nonzero quotient comparison, central marked Quot comparison and SURJECTIVITY.
4. `WentworthPlumbingOriginalFullDiskRawNoncentralHomeomorph.lean` — old raw family homeomorphic to OPEN full raw nonzero stratum and full physical sewing CONTINUOUS there, using the same actual original fixed ambient topology.
5. `WentworthPlumbingOriginalFullDiskRawCentralHomeomorph.lean` — central full raw stratum homeomorphic to unchanged two-full-old-curve sum, physical sewing separately CONTINUOUS there, central stratum CLOSED in raw total.
6. `WentworthPlumbingOriginalFullDiskRawReciprocalBound.lean` — true positive and negative raw cut quadratic inequalities `‖t‖≤‖z‖²`, `‖t/z‖≤‖z‖` and marked center zero ⇒ t=0.
7. `WentworthPlumbingOriginalFullDiskRawReciprocalNodeLimit.lean` — exact physical wedge, extended complex reciprocal, product equation, uniform bound, filter-level `ContinuousWithinAt` at the genuine central node.
8. `WentworthPlumbingOriginalFullDiskRawReciprocalContinuousOn.lean` — entire physically retained wedge `ContinuousOn` using the central filter limit and ordinary analytic division away from denominator zero.
9. `WentworthPlumbingOriginalFullDiskPropernessReduction.lean` — exact raw-image equality for each complete sewn parameter preimage, compact-full-subtype lift and `fullProjection_compactPreimage_of_continuousRaw` with ONE explicitly OPEN genuine raw physical sewing continuity premise.

**Source-level certification audit:** all NINE files READ BACK from the same existing branch, zero actual proof declarations `sorry`, `admit` or `axiom`; no Lean/lake compilation, CI/Actions, axiom provenance check or new Git branch. An incidental proof-hole scanner match in a documentation sentence was corrected by a small `[skip ci]` commit. No statement has been kernel-certified.

### CURRENT ordered mathematical gaps after eleventh iteration

1. **G1C-3E3a-R2 — FIRST OPEN: JOINT continuity of exact `P.fullRawSewing` at shrinking t=0 seam on BOTH original projective curve marked charts, in corrected five-source topology.** Its restrictions to open t≠0 and closed t=0 source strata are source-level continuous and the difficult local scalar reciprocal is now `ContinuousOn` on the exact raw retained wedge. Construct true raw ORIGINAL plus/minus marked-chart neighborhoods, map the retained raw points to the corrected Ω coordinate region by `(z,R(t,z))` and `(R(t,w),w)`, prove these jointly continuous by actual old marked chart maps and new physical wedge continuity, prove their attachment equal the SAME physical raw sewing map. Ordinary old fixed-curve exterior/core regions must use their corrected t-continuous full-disk original maps. Then derive GLOBAL `Continuous P.fullRawSewing` by original raw open cover. No abstract continuity hypothesis may substitute at this stage.
2. **G1C-3E3a-R4 — CONDITIONAL, open until (1):** compact preimages for every compact set in the full complex parameter disk, including t=0, follow formally via `fullProjection_compactPreimage_of_continuousRaw` ONCE the physical continuity in (1) is established. The RAW compactness itself is source-candidate filled.
3. **G1C-3E3a-R5 — OPEN independently:** corrected extended TOTAL T2/Hausdorffness, not merely the compact Hausdorff original central quotient or each old compact fibre; may require closed global physical sewing relation or actual chart separation.
4. **G1C-3D3 — OPEN:** original central convergent analytic local-ring sheaf isomorphism `ℂ{z,w}/(zw)` and genuine analytic normalization maps of the TWO unchanged old marked compact curves. Mumford's imported `NodeRing` supplies algebraic polynomial structure only.
5. **G1C-3E3b — OPEN:** analytic flatness and semistability, relative regularity off node, appropriate stability/genus hypotheses.
6. **G1C-3F — OPEN:** old separately constructed fixed-t original sewn compact curves' topological and complex-analytic structures agree EXACTLY with induced fibres of the corrected full extended family.
7. **G1C-4 — OPEN:** physical global original Arakelov harmonic Dirichlet solution, matched H¹ boundary trace/normal and signed Neumann jump of the actual sewn compact curves.
8. **G2 — OPEN:** actual original primed jump spectral determinant, relative zeta/Fredholm, limiting normalized 1/2.
9. **G3 — OPEN:** original BFK/disk determinant gluing with physical zero-mode/length and normalization factors.
10. **G4 — OPEN:** original Fay/period/prime-form/Arakelov forms and Polyakov–Alvarez anomaly on the SAME global extended family.
11. **G5 — OPEN:** Faltings delta, genus-one anchor and unconditional bosonization coefficient.

**NEXT iteration:** establish true old marked-coordinate raw-to-node chart continuity and the SAME original sewn point comparison under the physical cut wedge, using the new globally uniform reciprocal limit. Prove actual total physical raw sewing continuity, then discharge properness via the exact compact raw preimage theorem; continue to Hausdorffness afterward. DO NOT redo noncentral atlas construction, local Fourier calculations, or the imported Mumford polynomial node algebra.

**No-compilation certification boundary remains absolute:** all results are uncompiled Lean source candidates; the gap list tracks mathematics, not falsely asserted kernel acceptance.


## Twelfth G1C iteration — 2026-10-12: ACTUAL continuous global physical sewing and compact-preimage properness, first remaining T2

**Starting CURRENT branch head:** `60c44c4f9e30943c002727a485e9a89a0b0f92cd` (contained a concurrent unrelated signed-Haar audit; its producer was not duplicated or modified).  
**Last source repair head before logs:** `746eeaf8d85ed2b69a6cdff3b655ef604bfb63a4`.  
**Execution:** EIGHT new original geometric `.lean` modules on the EXISTING `codex/wentworth-branch` plus two focused source repairs. No Lean/lake compilation, new branch, GitHub CI/Actions or recursive axiom provenance audit. All eight newly added source files were read back and static declaration-line scans found ZERO literal `sorry`, `admit`, `axiom`. These remain **UNCOMPILED SOURCE CANDIDATES**, NOT kernel-verified Lean proofs.

### First missing theorem from eleventh iteration

The previous round had a single physically correct CLOSED full-disk moving-cut raw source of two unchanged original projective compact curves with COMPACT preimages over all compact complex parameter sets, a literal SURJECTIVE parameter-preserving map `fullRawSewing` into the corrected five-source extended family, and true reciprocal wedge `ContinuousOn` `R(t,z)=t/z` (with R(t,0)=0) under `‖t‖≤‖z‖²`. The only condition in the earlier sewn compactness reduction was continuity of the ACTUAL full raw sewing map across shrinking t=0 seam; noncentral/central stratum-wise continuity alone was insufficient.

### A. Real original marked RAW→NODE coordinates, not detached reciprocal scalars

`WentworthPlumbingOriginalFullDiskRawMarkedNodeCoordinates.lean` defines physically retained POSITIVE and NEGATIVE old marked source subsets of the original FULL complex parameter × the SAME fixed old complex projective curves, with old original chart source and original fixed outer bounds. The true original raw allowed cut supplies the exact wedge condition. Positive coordinates are `(z,R(t,z))`; negative are `(R(t,w),w)`; each is proved to lie in the independently constructed actual local node Ω, preserve the original smoothing parameter `zw=t` including central zero, and jointly continuous as a pulled-back map of the ACTUAL original curve and t coordinates. No new family is supplied as a premise.

### B. Source-wide physically sewn point equality on BOTH original curves, INCLUDING t=0

`WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing.lean` proves on EVERY true marked raw point:
```
fullRawSewing(fullPlusRawNodeIntoRaw x)
  = centralLocalIntoExtended(fullPlusRawNodeCoordinate x);
fullRawSewing(fullMinusRawNodeIntoRaw x)
  = centralLocalIntoExtended(fullMinusRawNodeCoordinate x).
```
At zero, R(0,z)=R(0,w)=0 and the original old marked chart inverse recovers the SAME point of the primitive two-full-original-curve central Quot. At nonzero t, the original physical wedge forces the positive raw point onto the old genuine OUTER balanced seam half and the negative raw point onto the INNER half, with true reciprocal t/w; equality is derived from actual `jointNeckPoint_outer`/`jointNeckPoint_inner` original-curve raw representatives via the existing fixed-ambient injective map. Therefore the raw sewing restrictions on BOTH true old marked sources are jointly continuous, not only pointwise similarly parameterized. A source-only revision removed an overbroad malformed `change ... at *` tactic in the negative reciprocal identity.

### C. All local source sets are OPEN in ONE original FULL raw carrier

The node-coordinate maps were originally defined on source subtypes of `FullParameter × originalCurve`; these would NOT suffice for a gluing continuity proof without showing they are OPEN in the original FULL raw topology. The new `WentworthPlumbingOriginalFullDiskRawPlusMarkedOpenEmbedding.lean` and `...MinusMarkedOpenEmbedding.lean` prove exactly this. They restrict the actual original fixed ambient plus/minus OPEN summand embeddings to the physically allowed full raw carrier via `Set.restrictPreimage_isOpenEmbedding`; on those allowed component sources the original old marked chart is `ContinuousOn` and the physical wedge reciprocal is `ContinuousOn`. Both true marked coordinate inequalities are hence OPEN in the relative allowed source, and the actual marked raw point source embeds OPENLY in `FullRawPoints`. A missing negative module import loop was corrected immediately without compilation.

`WentworthPlumbingOriginalFullDiskRawFixedCoreOpenEmbedding.lean` constructs the two unchanged original FULL-DISK fixed projective curve exterior point maps into the SAME physical full moving-cut raw source. Since balancedRadius(t) < initial fixed old marked radius R0 for every t (including zero), all original exterior points survive the physical moving cuts. Each original exterior source OPEN EMBEDS into the raw carrier; the actual full raw sewing agrees literally with the previously constructed corrected FULL-DISK plus/minus original sewn core maps, hence is continuous on both open core source regions.

### D. Five OPEN regions cover the FULL raw projective-curve family

`WentworthPlumbingOriginalFullDiskRawFiveRegionCover.lean` proves that EVERY physically retained original full raw point belongs to one of the following TRUE OPEN embedded sources:

1. old t!=0 moving cut raw stratum, previously homeomorphic to `TotalPreglued`;
2. entire complex disk × unchanged old positive fixed compact-curve exterior;
3. entire complex disk × unchanged old negative fixed compact-curve exterior;
4. true original positive marked raw node neighborhood;
5. true original negative marked raw node neighborhood.

For t=0 both FULL original curves survive. A central point is either outside its original fixed initial marked closed disk (hence in an old full-core source) or inside that disk, where the original hA chart bound gives the true old marked coordinate norm ≤R0<exp(b), and reciprocal R(0,z)=0 automatically satisfies the other coordinate bound. Thus both central original marked nodes and all ordinary central original curve points have genuine open raw neighborhoods.

### E. Unconditional source-level joint continuity of original physical raw sewing

`WentworthPlumbingOriginalFullDiskRawSewingContinuous.lean` gives a specific open-neighborhood proof: for an arbitrary sewn-target OPEN set U and a raw point x mapping into U, choose one of the FIVE open embedded original raw source maps whose range contains x. The preimage of U under physical sewing composed with that source map is OPEN by the corresponding already sourced local continuity. Its image under the genuine raw OPEN EMBEDDING is an OPEN neighborhood of x contained in the full sewing preimage of U. Since all raw points are covered, every target-open preimage is open. This proves the SOURCE-CANDIDATE global theorem
`OriginalFixedTwoCurvePlumbing.fullRawSewing_continuous`
in the CORRECTED five-source total sewn family topology. It is not a false inference from separately continuous t!=0 and t=0 strata.

### F. First UNCONDITIONAL full-disk compact-preimage source theorem

`WentworthPlumbingOriginalFullDiskPropernessUnconditional.lean` substitutes the newly sourced physical global continuity directly into the previous conditional raw-image reduction, eliminating its single explicit premise. It declares
`fullSewn_compactPreimage` for every compact set in the full parameter subtype and
`fullProjection_compactPreimage` for EVERY compact set K⊂ℂ within the original FULL admissible disk, INCLUDING K with 0 or accumulating at zero. Its proof is continuous physical image of the actual CLOSED raw family compact over K, with exact parameter-preserving sewing image equality and actual SURJECTIVITY. **This is topological compact-preimage properness at SOURCE LEVEL, not proof of total Hausdorffness or a proper flat analytic morphism.**

### Eight new `.lean` modules, all on same existing branch

1. `WentworthPlumbingOriginalFullDiskRawMarkedNodeCoordinates.lean` — original plus/minus raw marked chart node coordinates jointly continuous through zero.
2. `WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing.lean` — exact ORIGINAL physical sewn point equality of raw marked coordinate and corrected Ω node attachment, both signs and all parameters.
3. `WentworthPlumbingOriginalFullDiskRawPlusMarkedOpenEmbedding.lean` — true open raw positive node source and local sewing continuity.
4. `WentworthPlumbingOriginalFullDiskRawMinusMarkedOpenEmbedding.lean` — independently true open raw negative node source and local sewing continuity.
5. `WentworthPlumbingOriginalFullDiskRawFixedCoreOpenEmbedding.lean` — positive and negative unchanged original full-disk fixed exterior sources open in the original moving raw space; physical sewn equality with corrected core maps.
6. `WentworthPlumbingOriginalFullDiskRawFiveRegionCover.lean` — genuine five-OPEN-region coverage of the entire original raw full-disk carrier including both uncut central curves.
7. `WentworthPlumbingOriginalFullDiskRawSewingContinuous.lean` — local-open-neighborhood proof of FULL physical raw sewing joint continuity in the corrected topology.
8. `WentworthPlumbingOriginalFullDiskPropernessUnconditional.lean` — UNCONDITIONAL full original sewn compact-preimage source results over all full-disk base compact subsets.

**Certification:** all eight read back; static declaration-line scan has no literal `sorry`, `admit` or `axiom`. This does NOT establish mathematical acceptance by the Lean kernel, type correctness of all Lean APIs, or imported axiom provenance. No Lean compilation, CI or Actions were run.

### CURRENT remaining gaps after twelfth bisection

1. **G1C-3E3a-R5 — FIRST MATHEMATICAL OPEN GAP: total T2/Hausdorffness of CORRECTED five-source t=0 sewn original family.** The full original raw source is a closed subset of a fixed original compact Hausdorff two-curve ambient product, and full raw sewing is now a SURJECTIVE CONTINUOUS source candidate with compact preimages over arbitrary compact base sets. But a continuous image of Hausdorff/compact need not be Hausdorff. Prove the ACTUAL global physical sewing equivalence graph CLOSED, with diagonal + moving reciprocal seam pairings at nonzero t + the unique original marked pair at zero; show this remains closed as t→0 (the original balanced seam radii shrink). Then identify the corrected sewn target topology with the corresponding quotient topology, or prove global point separation directly using the actual full complex ℂ² original atlas and original curve charts. The central marked Quot, nonzero fibres and local Ω separately T2 are not enough without their global compatibility.
2. **G1C-3D3 — OPEN:** original t=0 convergent analytic local ring sheaf `ℂ{z,w}/(zw)` and genuine normalization into both unchanged original marked projective curves, not merely polynomial Mumford node algebra.
3. **G1C-3E3b — OPEN:** flatness, semistability and proper *holomorphic* morphism status (needs actual analytic sheaf and separation), relative smoothness off node, stability/genus as appropriate.
4. **G1C-3F — OPEN:** compare older separately built fixed-t compact sewn quotient curve analytic topology with the t-fibre induced by the corrected full-disk family; continuous old inclusion and old source atlas alone do not certify exact induced structure.
5. **G1C-4 — OPEN:** physical full geometric Arakelov harmonic Dirichlet solution, matched boundary H¹ normal trace and signed global Neumann jump on actual original sewn compact surfaces.
6. **G2 — OPEN:** primed actual physical jump determinant/zeta-Fredholm, normalized t→0 factor 1/2.
7. **G3 — OPEN:** real BFK and shrinking disk determinants with physical length/zero-mode constants.
8. **G4 — OPEN:** original global Fay/period/prime-form/Arakelov, Polyakov–Alvarez anomaly on same corrected degenerating family.
9. **G5 — OPEN:** actual global Faltings delta, genus-one anchor and unconditional Wentworth bosonization constant.

**Next iteration bisection:** prove closedness of the global ORIGINAL physical seam equivalence graph including the collapsing t→0 seam, then establish Hausdorffness for the same corrected extended sewn family. Do NOT redo already source-built raw compactness, noncentral Fourier or Mumford polynomial node. No-build/no-CI rule remains active.


## Thirteenth G1C iteration — 2026-10-12: original full-disk physical equivalence CLOSED, real quotient topology and global T2

**Starting existing original Wentworth branch HEAD:** `487b57aae5252ac17c3b56a33d027a2de9504bd0`.  
**Last mathematics source commit before log update:** `d220624aa6031495f9a3295659ff631f27e91194`.  
**Execution:** FOURTEEN new mathematical Lean source modules on EXISTING `codex/wentworth-branch`, plus focused source-only fixes to original old-fibre Σ equality and balanced radius positivity. No new branch, no Lean/lake compilation, no GitHub CI/Actions or recursive axiom audit. All fourteen new modules were read back from the same branch and a static declaration-line scan found no literal `sorry`, `admit`, or `axiom`. **Every new theorem below is an UNCOMPILED SOURCE CANDIDATE and may still have elaboration/proof/API errors.**

### Prior first mathematical gap and actual bisection

The twelfth round had a source-candidate FULL original two-curve complex analytic total atlas in the CORRECTED five-source topology, locally holomorphic parameter t (zw at original central node), a CLOSED original full raw moving-cut family, a continuous surjective physical `fullRawSewing`, and unconditional compact parameter preimage candidates for all compact sets in the full disk INCLUDING zero. **But global T2/Hausdorffness did not follow** from these statements: a continuous image of compact Hausdorff spaces or individually Hausdorff fibres can still be non-Hausdorff.

The thirteenth round bisected this into THREE distinct mathematical problems and supplied source candidates for all three: exact globally closed ORIGINAL sewing kernel; equality of the corrected topology and the actual physical raw quotient topology; a CLOSED physical quotient map with compact real equivalence classes giving global Hausdorffness.

### A. Exact ORIGINAL full physical seam relation and closed graph

The old original fixed-t mathematical source already classified the generated primitive `CutGlued` equivalence as the diagonal plus both orientations of one true reciprocal seam circle. Instead of rebuilding or postulating it globally, construct real full-disk seam complex-coordinate triples
```
(t,z,w) ∈ D × ℂ × ℂ,
|z| = |w| = sqrt(|t|),  z*w=t.
```
The equations are JOINTLY CLOSED, and the original full-disk parameter bound enforces `|z|,|w|<exp(a0)` uniformly, so over ANY compact K⊂FullParameter their parameter space is a CLOSED subset of the COMPACT `K × closedBall(0,R0)²`. At zero, both coordinates MUST vanish: there is ONLY the single original old marked-center seam pair. The original marked inverse charts map these triples JOINTLY CONTINUOUSLY to the actual retained plus and negative full raw projective compact-curve points; the two oriented seam RAW images over K are thus COMPACT and CLOSED in the actual Hausdorff original raw product.

The source proves these pairs are physically equal under the actual `fullRawSewing`: at t=0 by the real old central marked-point quotient, for t≠0 by the earlier old physical `seamPlusOfCircle` and `seamMinusOfCircle` pairing and real `Quot.sound`. Crucially the CONVERSE at t!=0 comes from the existing fixed-t `inclPlus_eq_inclMinus_iff`: any cross-component equality gives the actual old original angular seam points, which give a corresponding compact full-disk triple by `balanced_circlePoint_product_eq`. Central cross equality is similarly only the two ORIGINAL marked centers, with same-component plus/minus original no-collapse.

The complete sewn kernel is therefore proved at SOURCE LEVEL to be EXACTLY
```
fullRawSewing(x)=fullRawSewing(y)
  iff  x=y
    or ∃ physical (t,z,w), (x,y)=(plusRaw(t,z),minusRaw(t,w))
    or ∃ physical (t,z,w), (x,y)=(minusRaw(t,w),plusRaw(t,z)).
```
No extra original curve point or different-parameter identification is admitted. For any compact full base K its kernel graph is exactly the union of the compact real original RAW diagonal over K and both compact original physical seam oriented graphs, hence COMPACT and CLOSED. To prove the ENTIRE kernel GLOBALLY CLOSED in the noncompact open parameter disk, the source uses an actual compact base neighborhood of each same-parameter raw pair: the complement of the local compact-base kernel contains that point in an OPEN neighborhood, while distinct-parameter pairs are separated by the continuous old smoothing parameter. No invalid infinite-union closedness argument is used.

### B. Corrected total topology is the ACTUAL physical raw quotient

The corrected five-source family topology was independently built from old noncentral, original central two-curve Quot, real analytic node Ω and both full-disk unchanged curve cores. Global closedness of the raw physical relation alone would NOT permit applying a compact quotient theorem if this target topology differed from the induced raw quotient.

The missing node comparison uses a genuine CLOSED two-sector cover of the original Ω:
```
Ω_plus  = { (z,w)∈Ω : |w|≤|z| },
Ω_minus = { (z,w)∈Ω : |z|≤|w| }.
```
These closed halves cover Ω INCLUDING zero and correctly allocate the central z-axis to the plus raw original curve and the w-axis to the negative curve. The naïve cut sectors `|z|≥sqrt(|t|)` or `|w|≥sqrt(|t|)` would be WRONG at t=0 and are NOT used. Each closed half has a literal CONTINUOUS raw section, given by `(t=zw, originalPlusMarkedChart.symm z)` or `(t=zw,originalMinusMarkedChart.symm w)`; physical inequalities ensure those old curve points genuinely survive the moving cuts. Source-level point equality proves the actual full raw sewing of each section is EXACTLY the corrected node attachment over its WHOLE closed half, including central marked points.

For ANY sewn subset V with OPEN fullRawSewing-preimage, both CLOSED half-sector inverse images of the node preimage of V are OPEN through their real continuous original raw sections. The complement of that node preimage is the union of its two CLOSED half complements, hence is closed; so the whole node preimage of V is OPEN. This solves the only subtle node component of the target quotient-topology comparison.

The other FOUR corrected source tests are proved from actual old original `totalSewingProjection` FINAL topology, original central primitive `Quot.mk` FINAL topology, and the two jointly continuous full-disk plus/minus old projective curve raw-core inclusions. Therefore the corrected target topology satisfies
```
IsOpen V ↔ IsOpen (fullRawSewing⁻¹(V))
```
and the actual literal physical `fullRawSewing` is a SOURCE-CANDIDATE `IsQuotientMap`. No abstract quotient map is substituted.

### C. Closed original physical quotient and global T2 separation

For any original full raw CLOSED A and compact parameter K, the real physical sewing saturation over K is the second projection of
```
{(x,y): fullRawSewing(x)=fullRawSewing(y), t(x)∈K, x∈A}.
```
The original kernel over K is COMPACT, so this closed intersection is COMPACT; its second projection is COMPACT, hence CLOSED in the original Hausdorff raw space. By local compactness of the FULL complex parameter disk, every raw point outside the global saturation has a compact K neighborhood and an OPEN neighborhood missing the closed saturated K-slice; the global saturation is CLOSED. The just-proved physical quotient-topology comparison then implies the image of EVERY closed raw A under `fullRawSewing` is CLOSED. Thus it is a real original **CLOSED QUOTIENT MAP**, not just a surjective continuous function.

Every old original sewn equivalence class is a continuous section of the globally CLOSED physical kernel, so it is CLOSED in the actual original RAW space; the old exact parameter preservation forces each class into a SINGLE original compact RAW t-fibre, hence it is also COMPACT. Distinct sewn points have DISJOINT compact RAW preimage classes. The old raw family is Hausdorff as a subtype of the original fixed complex parameter × two old Hausdorff compact curves, so Mathlib `SeparatedNhds.of_isCompact_isCompact` gives disjoint OPEN RAW neighborhoods of their classes. Complements pushed under the CLOSED physical quotient projection give OPEN sewn neighborhoods of the distinct points, and surjectivity ensures those two sewn opens are DISJOINT. The source culminates in the intended **GLOBAL `originalExtendedTotal_t2Space_repaired : T2Space P.ExtendedPoints`** for the actual corrected five-source original full-disk t-family INCLUDING the old marked central Quot.

This is a legitimate source-level topological separation architecture, not the false implication "compact fibres ⇒ total Hausdorff".

### Fourteen new `.lean` source modules (mathematical dependency order)

All under `RequestProject/Archimedean/`:

1. `WentworthPlumbingOriginalFullDiskSeamCoordinatesCompact.lean`: full closed complex balanced seam triple locus, compact over arbitrary compact full base K; central zero uniqueness.
2. `WentworthPlumbingOriginalFullDiskSeamRawGraphCompact.lean`: genuine original marked inverse-chart seam raw endpoints, jointly continuous, both oriented compact/closed raw seam graphs over K.
3. `WentworthPlumbingOriginalFullDiskSeamRawPairSameSewing.lean`: actual original physical full sewing identifies every balanced seam pair at t≠0 and the two original central marked centers at zero.
4. `WentworthPlumbingOriginalFullDiskSewingNoncollapse.lean`: full sewing same-parameter theorem; original central plus/minus no-collapse and unique central cross mark pair; reuse old fixed-t same-component no-collapse.
5. `WentworthPlumbingOriginalFullDiskSeamConverseNonzero.lean`: converse to physical seam pairing at each nonzero t via ALREADY built old original CutGlued cross-seam theorem and actual balanced complex circle points.
6. `WentworthPlumbingOriginalFullDiskSewingKernelExact.lean`: exact entire full raw physical equality relation = diagonal or either oriented original compact balanced seam pair.
7. `WentworthPlumbingOriginalFullDiskSewingKernelCompactClosed.lean`: entire equivalence graph COMPACT/CLOSED over every compact K via diagonal compactness and two genuine compact seam orientations.
8. `WentworthPlumbingOriginalFullDiskNodeClosedSectorRawSections.lean`: two CLOSED real Ω sectors covering entire original node and continuous positive/negative real original raw sections, including zero.
9. `WentworthPlumbingOriginalFullDiskNodeSectorRawSameSewing.lean`: physical full raw sewing of BOTH closed-sector sections equals exact corrected Ω node attachment, not just scalar local models.
10. `WentworthPlumbingOriginalFullDiskNodeQuotientOpenTest.lean`: closed-cover theorem plus original raw-sector sections give corrected node openness whenever its physical full raw sewing preimage is open.
11. `WentworthPlumbingOriginalFullDiskSewingQuotientTopology.lean`: source tests on all FIVE real old-curve/node sources; corrected five-source sewn topology = actual physical full raw quotient topology, and `IsQuotientMap`.
12. `WentworthPlumbingOriginalFullDiskSewingKernelGloballyClosed.lean`: promote compact-base kernel closedness to GLOBAL physical kernel closedness via full disk local compact neighborhoods.
13. `WentworthPlumbingOriginalFullDiskSewingClosedMap.lean`: closed saturation via projected compact K-kernels, global closedness via local compactness, and full raw sewn projection `IsClosedMap`.
14. `WentworthPlumbingOriginalFullDiskExtendedHausdorff.lean`: compact old raw equivalence classes, disjoint original RAW opens, CLOSED quotient map descent and actual global T2/Hausdorff `ExtendedPoints` theorem in CORRECTED topology.

**Verification and certification:** GitHub READ-BACK confirmed every one of the 14 new modules at the same branch. A STATIC scan detected zero literal declaration lines beginning `sorry`, `admit` or `axiom`. Two source-only fixes replaced a guessed balanced-radius nonneg lemma with Mathlib `Real.sqrt_nonneg` and extracted the same fixed-t dependent `Sigma` quotient equality before applying the original plus/minus no-collapse. **No Lean/lake compilation, CI/Actions, kernel checking, axiom audit or new branch occurred. None of the new declarations is kernel-certified.**

### UPDATED remaining-gap list, after thirteenth bisection

1. **G1C-3D3 — FIRST OPEN MATHEMATICAL LEAF: the TRUE original central analytic structure sheaf, convergent nodal local ring and normalization.** The corrected actual extended total point space now has a SOURCE-CANDIDATE two-dimensional complex analytic atlas, locally holomorphic t=zw projection, global T2/Hausdorffness and compact parameter preimages. BUT formalizing an `IsManifold ℂ²` of the total space does not automatically identify the singular central fibre's analytic local RING. Prove the genuine sheaf-theoretic central zero locus has stalk `ℂ{z,w}/(zw)`, including multiplication ideal, analytic restriction from the actual corrected Ω chart, and the normalization branches from the SAME two old projective marked curves. The already reused Mumford polynomial `NodeRing ℂ 0` is useful algebraic input but does NOT equal the convergent analytic germ without comparison.
2. **G1C-3E3b — OPEN:** genuine relative analytic FLATNESS / semistable ordinary node and relative smoothness off central node, proper holomorphic morphism after identifying actual analytic structure sheaf and stability/genus criteria when required. Compact-preimage and T2 SOURCE CANDIDATES are now in place, not accepted analytic properness certificates.
3. **G1C-3F — OPEN:** exact comparison of previously separately built original fixed-t compact sewn quotient complex curve topology/analytic atlas with the induced fibres of this one corrected full-disk actual analytic total family.
4. **G1C-4 — OPEN:** physical full sewn original Arakelov-metric harmonic Dirichlet extension and signed normal/H¹ boundary trace geometry of actual compact sewn curves.
5. **G2 — OPEN:** real original primed Neumann jump spectral determinant, trace/zeta/Fredholm and normalized shrinking limit factor 1/2.
6. **G3 — OPEN:** original genuine BFK gluing and disk determinant with physical boundary lengths and zero-mode constants.
7. **G4 — OPEN:** original global Fay/period/prime-form/Arakelov, Polyakov–Alvarez anomaly of SAME central smoothing family.
8. **G5 — OPEN:** genuine Faltings delta, genus-one anchor and unconditional original Wentworth bosonization coefficient.

**Next iteration:** attack the original central `t=0` ANALYTIC sheaf and normalization, starting from the ACTUAL corrected Ω relative chart with exact t=zw, and do not confuse the total smooth complex dimension-two atlas with the singular central-fibre `ℂ{z,w}/(zw)` local-ring statement. Alternatively the old fixed-t relative atlas comparison G1C-3F is independent and useful. Do not redo full raw compactness, closed seam, quotient topology or global T2 source work.

**Strict verification boundary remains:** all source-candidate completed claims may fail Lean elaboration; the user prohibits compilation. Do NOT report them as kernel-certified, nor represent compact-preimage plus T2 as completed analytic flatness or bosonization.
