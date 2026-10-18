# DRR CP2: actual nodal-chart cotangent naturality square (2026-10-11)

Status: LOCAL SOURCE CANDIDATE ONLY; not compiled by Lean, no axiom receipts yet. Branch: codex/drr-branch. This follows NodeChartUnit.lean and the already integrated thick-node determinant modules; no unnecessary rebuild or CI execution was triggered.

## Construction over the original rings

Let R be an arbitrary commutative ring; t in R; e >= 0; u in R^×. Set s=u^e, A'=R[x',y']/(x'y'-(ut)^e) and A=R[x,y]/(xy-t^e). The earlier NodeChartUnit.unitChartNodeAlgHom is the actual R-algebra map F:A'->A given by x'↦sx, y'↦y, and the earlier equation-compatibility proof shows it respects the hypersurface relation.

New NodeChartCotangentNaturality.lean:

* Proves the ORIGINAL nodeCotangentMap (a,b)↦ax-by is natural over ALL chart-algebra coefficients, not only R constants: F(a x'-b y') = (sF(a))x-F(b)y.
* Proves F carries the original node support ideal (x',y') into (x,y).
* Constructs the map on ACTUAL node-residue quotient rings induced by this F, using Ideal.Quotient.liftₐ.
* Proves its equality with the existing normalized residue transition (nodeResidueEquiv / Ideal.quotientEquivAlgOfEq), using surjectivity of the original base R→NodeResidue; this identifies coordinate-induced and independently normalized cokernel maps, not just their Picard classes.

New NodeChartKaehlerPullback.lean:

* Constructs the genuine universal Kähler map Ω[A'/R]→Ω[A/R] from KaehlerDifferential.map under the exact F-algebra structure; no new abstract map is postulated.
* Proves d(x')↦s dx and d(y')↦dy using the actual Derivation.map_algebraMap (s lies in R).
* Proves semilinearity over F and the transformation on every expression supplied by the repository's original nodeFormsCoord.
* Constructs the dualizing-module transport using the actual nodeOmegaEquiv conormal frame (and F on the coefficient).
* Proves the FULL original nodeCanonicalMap R ((ut)^e) -> nodeCanonicalMap R (t^e) square under these maps, first on coordinate forms, then for all Kähler differentials by the already-proved nodeFormsCoord_surjective.

The exact commutative square is

    NodeOmegaFramePullback (nodeCanonicalMap_new η)
       = nodeCanonicalMap_old (KaehlerPullback_F η)

for η in Ω[A'/R], in the original node modules, not an assigned degree equality. It is conditional only on the original node parameter being a nonzerodivisor (needed for nodeOmegaEquiv).

## Critically not yet proved

The chosen dualizing transport is **frame-normalized** using the existing nodeOmegaEquiv. Although the algebraic Jacobian and conormal equation both scale by s=u^e and their ratio is 1, its *formal identification* with the intrinsic determinant-of-conormal (lci adjunction) functorial transport under F is still open. In particular no base-change or quasi-isomorphism gluing for the original global arithmetic surface has been proved here, nor its finite Mumford-section orders, canonical Mumford section CP1, or genuine Quillen/Deligne/Faltings metric normalization CP6. Arbitrary etale coordinate transformations are more general than x'↦s x, y'↦y.

## Verification

No local lean/lake or Mathlib cache; these Lean modules and #print axioms audit are UNCOMPILED source candidates, not mathematical proof certificates. Lean API signatures used here were checked against the project's pinned Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 (KaehlerDifferential.map, map_D, IsScalarTower.of_algHom, Ideal.quotientEquivAlgOfEq, etc.).

A locally executed Python-standard-library exact Fraction regression passed 20,000 randomized unit chart, original cotangent-square and conormal/Jacobian identity cases; an additional 120 symbolic cases passed. The regression is a mathematical sanity check, not an implementation of the Lean kernel.

To verify in a compatible checkout:

    lake build RequestProject.Mumford.NodeChartCotangentNaturality
    lake build RequestProject.Mumford.NodeChartKaehlerPullback
    lake env lean RequestProject/Mumford/NodeChartKaehlerPullbackAudit.lean
    python3 docs/node_chart_full_naturality_regression.py
