# Wentworth — permanent iteration-by-iteration remaining-gap log

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Working branch:** `codex/wentworth-branch`  
**Last refreshed:** 2026-10-12 (America/New_York)  
**Primary objective:** formalize original Wentworth bosonization normalization from actual global Riemann surfaces, not merely the reverse conditional recurrence.

## Update convention for EVERY iteration

1. Read the CURRENT branch head and inspect related existing modules before producing more source.
2. Append a dated iteration entry HERE, with concrete module names/commits, exact mathematical consequences and outstanding assumptions; simultaneously refresh the detailed `WENTWORTH_BISECTION_GAP_REGISTER_2026-10-12.md`.
3. Give every gap one of **source-candidate**, **partially addressed**, **mathematically open**, or **kernel-verified**. `source-candidate` explicitly does NOT mean elaborated Lean.
4. Bisection must identify the first original-geometric theorem not produced. Do not promote a conditional theorem, an externally supplied family/metric, or a bare determinant number into a completed genuine geometric proof.
5. Never equate a local cut-and-sewn quotient with a proper holomorphic smoothing family without an actual complex analytic atlas and t-dependence.
6. Per current user instruction, no Lean compilation/CI/new branch. Reuse prior producers and commit on the EXISTING branch.

## Current gap table after iteration 2026-10-12 / G1C-fixed-curve construction

| ID | Substantive target | Current status | Exact next unsolved junction |
|---|---|---|---|
| G1A | Original one-cap real/complex exterior DtN on maximal H¹; exact two-circle physical normal and rank-one correction | **Source-candidate** | Kernel acceptance/axiom provenance remains untested at user's no-build instruction; full complex harmonic PDE converse is not asserted |
| G1B | True angular sewing on Haar L², two-cap scaled DtN, zero/length accounting, rank-one correction and small-mass constant kernel | **Source-candidate** | Identify these with actual cut-surface physical harmonic boundary operators in a global analytic smoothing |
| G1C-1 | Two FIXED original compact curves and charts; remove genuine disks for all small nonzero t; construct actual geometric quotient with no unintended point collapse and continuous scalar descent | **New source-candidates this iteration** | Show global quotient Hausdorff and give genuine complex analytic seam charts |
| G1C-2 | Holomorphic collar atlas across glued seam, Hausdorffness and a complex manifold structure on each X_t | **Mathematically open** | Prove neckPoint continuous, open and locally bijective; holomorphic transitions with BOTH unchanged original chart atlases; quotient closed-equivalence/Hausdorff |
| G1C-3 | Proper holomorphic t-family over fixed punctured disk and stable nodal central fibre at t=0 | **Mathematically open** | Build a TOPOLOGY/complex structure on the TOTAL family varying in t, prove relative holomorphic charts, properness and flat/noncentral smoothness; attach the two marked points and central node |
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
