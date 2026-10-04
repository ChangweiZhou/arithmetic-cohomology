# S6: the actual global dual sheaf complex and concentration

The original all-column S3B complementary-twist row is now a genuine global complex of module sheaves. Its actual sheaf homology vanishes in every degree other than the regular-immersion codimension c. The remaining top-degree identification with the geometric Serre target is still open.

## Actual global and local maps

`s3bDualSheafDifferential` glues the already defined transpose of the original S3B differential. On every subopen of every standard chart its action is exactly `s3bAffineDualDifferential`. Its consecutive maps compose to zero, and `s3bDualSheafComplex` retains every natural-number column.

`s3bDualSheafSectionHomRowIso` identifies the evaluated complex with the original omegaPN-valued Hom row through the prescribed complementary-twist pairing in every degree. `s3bDualSheafSectionExtEquiv` therefore computes its section homology by the actual modern Ext group.

The affine basis is proved to cover the entire ambient projective scheme. Points over the closed image use simultaneous original equation, line and standard-twist frames. Points outside the image use its open complement. On an affine open with empty inverse image, the actual source section module is zero, so the actual Ext group and S3B Hom-row homology vanish in every degree.

## Checked sheaf concentration

`s3bDualSheafComplex_exactAt_of_ne_codimension` and `s3bDualSheafHomology_isZero_of_ne_codimension` apply to the original global complex for every q different from c. Degree zero uses the actual complex short complex, so no positive-degree exclusion is hidden.

The proof evaluates the actual kernel lift on the proved basis. Sectionwise exactness supplies local preimages, the evaluated kernel inclusion is monic, and local surjectivity makes the genuine sheaf kernel lift epi. The underlying-sheaf epimorphism reflection is explicit. This argument does not assert exactness of sections on arbitrary opens.

The hypotheses are the original closed immersion and regular atlas, genuine local rank one of L, and the original noetherian/finitely-presented hypotheses for its S3B resolution. No flatness or projectivity of the pushed-forward sheaf is introduced.

## Sign and independent target

The column units are explicitly

`s_m = (-1)^(m*N - choose(m,2))`,

with subtraction in the integer exponent. The proved recurrence is

`s_(m+1) * (-1)^(N-m) = s_m`.

In total degree m+p this converts the original horizontal coefficient `(-1)^(N-m-p)` to the standard coefficient `(-1)^p`. At c+1=N, the coefficient-ring value of s_c is exactly the already established exterior-order sign `(-1)^(c*(c-1)/2)`. These scalar identities are checked; their assembly into the final total-complex comparison remains open.

`lineInverseOfFrames` is built from the reverse transitions of the original L frames and has a genuine tensor evaluation isomorphism. The chosen global `lineInverse` uses only L's supplied local rank-one property. `arithmeticSerreTarget` is independently defined as the existing `omegaAdj` tensored with that actual inverse line, and is proved locally rank one. It is not defined from Ext coordinates.

`s3bDualCycleSheaf` is the genuine kernel of the global differential. `s3bDualCycleExtMap` is a linear map from its actual affine sections to actual Ext, prescribed by the original closed Hom representative and its `extMk` class. The map from this cycle sheaf to the independent geometric target is the next remaining consumer.

## Verification and remaining boundary

Ten production modules and one named audit have exact passing source/import/artifact receipts. Twenty complete named types and axiom closures use only `propext`, `Classical.choice`, and `Quot.sound`. Existing compiler limits were retained. This is focused validation, not a full-project build.

- [Evidence manifest](../verification/s6-dual-sheaf-20261004/manifest.json)
- [Complete focused types and axiom closures](../verification/s6-dual-sheaf-20261004/type-axiom-audit.log)

Still required: the actual top-cycle sheaf map to the independent adjunction/inverse-L target, its kernel and surjectivity, the resulting top sheaf-homology identification, the standard-intersection section comparison, and the finite Čech total comparison retaining every original column. The final degrees remain c+q with c+1=N, and the trace direction remains G_F to D_N(P).

The global finite-model Serre map, codifferent/trace compatibility, canonical integral determinant transport, and model/homotopy coherence remain open. This update does not claim full S6, canonical SERRE_lambda, intrinsic dualizing-sheaf independence, or embedding independence.
