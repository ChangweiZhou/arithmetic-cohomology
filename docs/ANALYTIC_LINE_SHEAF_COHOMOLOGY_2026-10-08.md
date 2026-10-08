# Actual analytic line Dolbeault and sheaf cohomology

The actual global line-valued Dolbeault complex now computes derived cohomology of the independently defined intrinsic holomorphic line sheaf in degrees zero and one, through explicit additive equivalences. The degree-one comparison is proved using genuine smooth-coefficient H¹ vanishing; no acyclicity hypothesis is supplied.

## Constructed analytic argument

The unchanged compact complex fibre is a real smooth manifold by restriction of scalars on its proved analytic atlas. Its already proved Hausdorffness and compactness produce actual smooth partitions subordinate to analytic-open covers. Their pullbacks through the actual global and frame charts are proved real smooth.

For a real smooth weight with topological support inside V, multiplication and extension by zero sends actual line sections on U intersect V to smooth sections on U. Boundary smoothness is proved from local vanishing of the weight and continuity of the actual inverse chart. The original frame transition law and restriction naturality are retained.

For each finite cover, the explicit primitive b_i = -sum_j extend(rho_j * c_ij) contracts every actual first Cech cocycle. Compactness refines arbitrary covers to finite subcovers. The existing injective-resolution Cech criterion then proves vanishing of actual derived H′¹ of the smooth degree-zero additive sheaf. The canonical Grothendieck structure supplies injectives and Ext on the actual small analytic site; neither is a geometric hypothesis.

Forgetting scalar structure retains the actual coefficient carriers, restrictions, inclusion and dbar maps. The resulting additive sheaf sequence is proved short exact using the same kernel and constructed local primitives. The true Ext connecting map is onto because the middle smooth sheaf has vanishing H′¹. Its kernel is exactly the image of the actual global dbar operator under the proved top-section identifications. This gives the full cokernel comparison, followed by the previously constructed standard complex-homology isomorphism. Degree zero uses the actual holomorphic kernel, its global sections and the existing derived H⁰-to-sections map.

## Main endpoints

All analytic declarations are under `ArithCoh.Archimedean`.

- `complexFibre_exists_smoothPartition`
- `complexFibreLineZeroSupportedExtend`
- `complexFibreSmoothLineCechPrimitive_coboundary`
- `complexFibreSmoothLineZero_cechH1Trivial`
- `complexFibreSmoothLineZero_H1_subsingleton`
- `complexFibreAdditiveDolbeault_shortExact`
- `complexFibreGlobalLineConnecting_surjective` and `complexFibreGlobalLineConnecting_ker`
- `complexFibreLineDolbeaultH0EquivSheafH0`
- `complexFibreLineDolbeaultH1EquivSheafH1`

Supporting generic results in `ArithCoh.SheafCoh` generalize the true Ext cokernel comparison from an injective middle sheaf to explicit H′¹ vanishing, and turn finite-cover Cech triviality on a compact space into genuine derived H′¹ vanishing.

## Exact scope

The geometric inputs are a number field K, a homomorphism sigma into the complex numbers, the given projective flat relative curve C with smooth generic fibre of relative dimension one, and an actual locally rank-one sheaf L for the short-exact and degree-one comparison conclusion. Hausdorffness, compactness, partitions, support extension, and smooth coefficient H′¹ vanishing are derived from the existing geometric constructions.

The comparison is additive. The intrinsic complex scalar action and its compatibility are a separate next step. No algebraic/analytic GAGA comparison, finite-dimensionality, harmonic representative, Hodge norm, spectral torsion, or Quillen isometry is claimed. No global dbar surjectivity, holomorphic H¹ vanishing, or higher-degree sheaf acyclicity follows from this checkpoint.

Codex's checkpoint `9e5ea5a3ca0d34e860b73305c9706735f0ab3176` constructs `arithmeticAcyclicInsertion` for the original S6 line under explicit vanishing of full integral H¹ of N(-E), with actual normalized geometric/model transport. Smooth coefficient H¹ vanishing here does not discharge that integral holomorphic premise. Both genuine maps are retained for the later algebraic/analytic and metric comparison. The integral filtration/S6 work remains with Codex; analytic comparison and Hodge/spectral realization remain with Sparkie.

## Verification

Eight new producers and their eight focused audits passed Lean 4.28.0 with Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All 43 queried closures are exactly `propext`, `Classical.choice`, and `Quot.sound`. The adjacent JSON records exact source hashes, selected declarations and actual exit/timing results; the focused-check file contains their compiler output. This is not a full shared-tree build or a full DRR claim.
