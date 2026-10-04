# S6: the geometric Serre top-homology sheaf

The top homology of the original all-column S3B dual sheaf complex is now identified with the actual geometric Serre target:

`H^c(D) ≅ i_*(omegaAdj(C) ⊗ lineInverse(L))`.

The concrete endpoint is `arithmeticS3BSerreHomologyIso`. Its cycle projection is the genuine sheaf morphism `arithmeticS3BSerreCycleMap`, with the prescribed signed original Ext coordinate. This closes the geometric top-homology sheaf gate. Global finite-model Serre duality and canonical determinant transport remain open.

## Original objects and hypotheses

The input is the existing `LCIProjectiveFlatRelativeCurve C`, its actual closed embedding `i` into projective N-space, its original regular-immersion atlas of codimension c, and a genuine locally rank-one module sheaf L. The original equation `c + 1 = N` remains part of C.

`D` is the literal `s3bDualSheafComplex`: every natural-number column of the original omega-valued S3B dual row is retained. The prior checked off-codimension sheaf exactness applies unchanged. The new top-homology construction also covers c = 0.

Finite presentation of `i_*L` is derived from the supplied line frames. The final arithmetic map, coordinate theorem, epimorphism and homology isomorphism install that derived proof inside their types and bodies, so the arithmetic endpoints carry no additional finite-presentation premise.

The target was constructed independently from the existing adjunction line and an actual inverse of L. The inverse line has a genuine tensor evaluation isomorphism. The adjunction line still uses the chosen embedding's original inverse conormal determinant and the actual pullback of the projective canonical line.

## Prescribed coordinates and global gluing

The local cycle coordinate first uses the original complementary-twist pairing to form the actual closed Hom representative, then its actual modern Ext class. The original coefficient frames and signed equation Ext coordinate give a quotient-ring coefficient. The actual closed-immersion quotient isomorphism transports that coefficient to the source section ring.

The independent target is expressed on a common refinement of the original conormal, canonical and L frames. Its transition is proved to be exactly the product of:

- the determinant of the reversed original conormal frame matrix;
- the literal embedding section map applied to the original omega coefficient transition;
- the reversed transition of the original L frames.

The original equation matrix computes the same conormal determinant. Thus reconstruction from the signed Ext coordinate gives the same actual target section for every simultaneous choice of original frames. It also commutes with literal section restrictions.

The adapted affine opens form a basis of the whole ambient projective scheme. The closed-image complement supplies the off-image branch, where actual target sections vanish. `ModuleBasisMap` extends the prescribed natural basis maps through the existing sheaf restriction equivalence and proves O-linearity locally. This produces the actual global cycle map with its original affine coordinate formula.

- [Actual target frames and original transition](../RequestProject/SerreLambda/SerreTargetFramesOmega.lean)
- [Actual global cycle map and arithmetic coordinate formula](../RequestProject/SerreLambda/S3BSerreCycleMap.lean)

## Actual kernel, surjectivity and homology

Sections of the actual cycle sheaf are linearly equivalent to the prescribed omega-valued Hom-row cocycles. The map to actual Ext is surjective. Its positive-degree kernel is the image of the original incoming boundary, while its degree-zero kernel is zero.

`s3bDualIncomingBoundarySheafMap` is the literal kernel lift of the original complex differential from `prev(q)` to q. The evaluated range equals the actual Ext-class kernel for every q. At q = 0 this is the original zero incoming differential. Source-index equalities are handled by typed range congruence and the kernel universal property.

The local map to geometric target sections is the actual Ext-class map followed by the prescribed additive equivalences, including the original signed equation frame and the actual source quotient map. It is therefore surjective and has exactly the Ext-class kernel. These statements extend to the proved ambient basis, including the off-image branch.

The resulting genuine sheaf short complex

`incoming term → top cycle sheaf → i_*geometric target`

is exact and its last map is epi. The homology isomorphism is constructed from that actual kernel and cokernel data. In particular, the quotient map is the already specified geometric cycle map.

- [Actual cycles, Hom representatives and Ext kernel](../RequestProject/SerreLambda/S3BDualCycleSections.lean)
- [All-degree original incoming boundary](../RequestProject/SerreLambda/S3BDualIncomingBoundary.lean)
- [Actual geometric homology isomorphism](../RequestProject/SerreLambda/S3BSerreHomology.lean)

## Verification

Fourteen production modules and one audit have matching passing source, recursive-input and installed-artifact receipts. The eighteen requested complete declaration types and axiom closures were checked. Every closure uses only `propext`, `Classical.choice`, and `Quot.sound`. Existing compiler limits were retained.

Validation is focused; no full-project build is claimed. Unchecked affine-row and later total-comparison drafts are excluded from this published cohort.

- [Exact source and verification manifest](../verification/s6-geometric-serre-homology-20261004/manifest.json)
- [Complete types and axiom closures](../verification/s6-geometric-serre-homology-20261004/type-axiom-audit.log)

## Remaining S6 boundary

The next consumer is the actual affine-section homology comparison on full standard intersections, with the canonical cycle-class/projection square. Its source has been independently reviewed but is not certified by this cohort.

Then the canonical smart-truncation span must be carried through the finite Cech total construction and compared with the unchanged original `G_F`. All original columns remain present on that side. The target degree is c+q with ordinary Cech differential, and the original trace direction remains `G_F → D_N(P)`.

The checked column signs and the signed cycle projection must be retained explicitly in that comparison. Their top-degree normalization, the actual global finite-model Serre map, codifferent/trace compatibility, canonical integral determinant transport, and model/homotopy coherence are still required.

This report does not claim full S6, canonical `SERRE_lambda`, intrinsic dualizing-sheaf independence, or embedding independence. The later analytic/Dolbeault programme has not begun.
