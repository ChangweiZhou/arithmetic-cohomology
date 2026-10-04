# S6: actual S3B Ext restriction and affine concentration

The original all-column S3B Hom row now commutes with actual affine restriction, including its prescribed modern Ext class map and its signed equation, source-line and omegaPN coordinates. The actual affine row vanishes away from the regular-immersion codimension and has the prescribed quotient coordinate in that degree.

## Concrete endpoint

`s3bAtlasLineTopExtCoordinate_restriction` states that restricting a closed complementary-twist section, taking its actual S3B Hom-row class and then its original signed top coordinate gives the literal quotient restriction of the original coordinate. The smaller-open closedness, terminal Hom square, source tensor square and omega tensor square are all proved from the original maps; none is supplied as an extra compatibility premise.

`atlasLineTopExtCoordinate_restriction` gives the same square directly on actual Ext. Its restriction is `Ext.mapExactFunctor` for flat extension of scalars, with the independently defined section-basechange isomorphisms at the source and coefficient endpoints. These maps are not defined by their Ext coordinates.

## Maps and concentration retained

- `actualSectionBaseChange` is the extension/restriction adjoint of the literal presheaf section restriction. Its naturality gives `s3bAffineSectionBaseChangeMap`, retaining every original resolution column and the actual augmentation.
- `affineResolutionExtendScalars` uses the standard mapped projective resolution. `equationExtExtendScalars_extMk` and its two-variable naturality theorem compare the actual modern Ext classes through the actual cochain/augmentation/representative maps.
- `s3bAffineHomRowExtEquiv_restriction` specializes that theorem to the unchanged S3B resolution and prescribed omegaPN-valued Hom row. The terminal square is proved on tensor generators using the actual twist multiplication and section restriction.
- The scalar and quotient tensor maps are the previously constructed actual endpoint isomorphisms. Their generator formulas identify them with the adjoints of the original coefficient maps. Only proved ideal equalities transport the quotient endpoints.
- The actual source-line and omega section maps are proved invertible from their genuine geometric frames. Their homomorphisms remain the original `actualSectionBaseChange` maps.
- The signed equation coordinate retains the verified exterior-order reversal. Its flat restriction law follows from the actual normalized Yoneda generator law and the genuine scalar action.
- `s3bAffineHomRow_eq_zero_of_ne_codimension` proves vanishing of actual Hom-row homology outside codimension c on each simultaneous affine equation/line/standard chart. `s3bAffineTopExtQuotientEquiv` identifies its degree-c homology with the actual embedding-kernel quotient as an ambient-ring module. No flatness or projectivity of the pushed-forward line sheaf is assumed.

The local hypotheses are a closed immersion, its regular equation atlas, an actual local trivialization of L, and a common affine open contained in a standard omegaPN chart. Restriction flatness follows from the actual affine open inclusion. The S3B specialization retains its original noetherian/finitely-presented hypotheses.

## Verification

Twelve production inputs and one named audit have exact passing source/import/artifact receipts. Twenty complete named types and axiom closures use only `propext`, `Classical.choice`, and `Quot.sound`. The focused checks used the existing compiler limits. This is not a full-project build.

- [Evidence manifest](../verification/s6-ext-restriction-20261004/manifest.json)
- [Complete focused types and axiom closures](../verification/s6-ext-restriction-20261004/type-axiom-audit.log)

## Remaining geometric and S6 boundary

The next geometric step is the actual complementary-twist complex of sheaves and its homology comparison with the independently constructed adjunction line tensored with the dual of L. The regular atlas covers the source scheme through inverse images, so the checked local concentration does not by itself give row exactness on every full ambient standard intersection. The refined affine basis, vanishing off the closed image, and quasicoherent cycle/kernel comparisons must still supply that step.

The actual total comparison must retain all columns and the totalization sign. Its degree index remains c+q, with c+1=N, and the final trace direction remains G_F to D_N(P). The subsequent global finite-model Serre comparison, codifferent/trace compatibility, canonical integral determinant transport, and model/homotopy coherence remain open. No full S6, canonical SERRE_lambda, intrinsic dualizing-sheaf independence, or embedding independence is claimed by this update.
