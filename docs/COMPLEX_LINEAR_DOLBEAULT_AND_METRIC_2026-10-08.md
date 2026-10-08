# Complex-linear Dolbeault comparison and a genuine smooth coefficient metric

The actual Dolbeault/sheaf H⁰ and H¹ comparisons are now complex linear for the independently constructed intrinsic scalar action on holomorphic sheaf cohomology. A smooth positive Hermitian metric on the actual line descent coefficients is also constructed, with coordinate-independent pairings. These are separate proved constructions; no Hodge or Quillen identification is imposed.

## Intrinsic complex action and the same comparison maps

Actual constant-scalar endomorphisms of the holomorphic ModuleCat sheaf are forgotten to additive sheaves and act on derived H′ through Ext functoriality. The module laws follow from the actual sheaf-map identities. Thus the complex action is not defined by transporting a vector-space structure through the desired comparison.

The scalar maps form a genuine endomorphism of the actual Dolbeault short exact sequence. Extension-class naturality proves that its connecting map is complex linear. In degree zero the actual H⁰-to-sections map is complex linear. In degree one, every actual Dolbeault class has a smooth one-form representative; on these representatives the previously checked comparison is exactly the genuine connecting map. Its linearity therefore upgrades that exact additive equivalence. Both degrees include explicit proofs that forgetting scalar linearity recovers the earlier checked additive maps, retaining the actual connecting-map convention.

Main endpoints under `ArithCoh.Archimedean`:

- `complexFibreHolomorphicLineSheafHModule`
- `complexFibreHolomorphicLineH0EquivSections`
- `complexFibreLineConnectingSectionsLinear`
- `complexFibreLineDolbeaultH0LinearEquivSheafH0`
- `complexFibreLineDolbeaultH1LinearEquivSheafH1`
- the corresponding `toAddEquiv` equalities

## Constructed smooth Hermitian coefficient metric

Compactness and local rank one supply a finite cover by actual frame charts. A genuine subordinate smooth partition is constructed on that cover. In frame i, the metric weight is the finite sum of rho_k divided by normSq(g_ik), using the original nonzero frame transitions.

Supported-product smoothness handles every boundary. Strict positivity follows from the actual partition sum and transition nonvanishing. Evaluated transition cocycles prove the exact inverse metric transformation law h_i = normSq(g_ji) * h_j. The resulting chart pairing is h_i * conjugate(a) * b; conjugate symmetry, sesquilinearity, positive diagonal and transition invariance are proved. In particular the pairing of actual smooth descent sections is independent of the chosen frame chart.

The constructor `complexFibreSmoothLineCoefficientMetric C sigma hSmooth L hL` takes no metric, weight or partition assumption. The precise remaining interface is identification with an independently constructed intrinsic point-fibre module. The current metric is on the actual descent coefficient model; it is not an integrated L² pairing, a harmonic cohomology norm, a spectral determinant or a Quillen metric.

## Inputs and remaining comparison

Inputs remain the given number field, complex embedding homomorphism, projective flat relative curve with smooth generic fibre of relative dimension one, and actual locally-rank-one L where used by local exactness and the metric cover. The global cohomology conclusion is about the intrinsic analytic holomorphic line sheaf. Algebraic/analytic GAGA, finite-dimensionality, harmonic representatives, integrated metrics and spectral torsion remain to be constructed.

Codex head `5c8a85ee7b5408b65a8454c55d36268cc36f9187` and its HodgePatch package are preserved. Its integral Andréief and quartic residue-patch estimates remain distinct from identifying a genuine compact Hodge pairing, patch measure, node mass or integral basis index. The constructions here do not discharge those missing analytic/arithmetic comparisons.

## Validation

Five new producers and three focused audit modules passed Lean4.28.0 with Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All36 selected closures use only `propext`, `Classical.choice`, and `Quot.sound`: ten intrinsic scalar-action endpoints, nine linear-comparison endpoints and17 metric endpoints. The finite-cover producer passed in an earlier first-error batch; its unchanged artifact is imported by the later successful metric audit. The adjacent JSON records the accepted individual module executions and exact current source hashes, and the text file retains their compiler output. No full shared-tree build or full DRR completion is claimed.
