# S6: actual L and omegaPN frames on the S3B Ext classes

The actual affine S3B Hom-row classes now have the required geometric frame-change factor: the original equation determinant, direct omegaPN coefficient transition, and inverse L transition. Every factor is computed from genuine geometric frames and maps; no transition identity is supplied as an extra premise of the concrete consumer.

## Checked endpoint

`s3bAtlasLineTopExtCoordinate_transition` applies to the actual Hom-row homology in the regular-immersion codimension. On a common affine refinement, changing the equation chart, the original L trivialization, and the standard omegaPN chart changes its quotient coordinate by:

`mk(det A) * mk(omega transition) * (L transition unit)⁻¹`.

The source Hom-row comparison remains the prescribed modern `extMk` map. Its degree index is the codimension; the later total comparison must use c+q with c+1=N. The already verified exterior-order reversal remains in each local coordinate and cancels only in the proved transition law.

## Actual maps behind the formula

- `sourceLineCoefficientFrame` is the literal pushforward-section identification, the coordinates of the original genuine line-sheaf trivialization, and the inverse of the actual affine quotient/source-ring equivalence. Its forward and inverse formulas are explicit.
- `omegaCoefficientFrame` is the existing canonical projective twist coordinate map.
- Both frames satisfy their original smaller-open section restriction formulas.
- `framedExtEquiv` is precomposition by the inverse source frame followed by postcomposition by the coefficient frame, using actual degree-zero Ext classes. Its inverse and same-ring morphism-square naturality are proved.
- Quotient scalar precomposition uses the already descended ambient scalar action, proved through quotient surjectivity.
- The L transition is a proved unit, with the reverse actual transition as its inverse. Its quotient restriction law is proved. The omega transition and its frame square use the original standard-chart coordinates.
- `atlasLineTopExtCoordinate_transition` combines these actual frame squares with the previously proved equation-determinant action on genuine Ext classes. The S3B Hom-row consumer then applies the already checked affine Hom-to-Ext equivalence.

The sheaf-level hypotheses remain the actual closed immersion, regular equation atlas and genuine local L trivializations on the common affine refinement. For the S3B specialization the resolved pushforward is finitely presented over the existing noetherian base, as in the original S3B input. No ambient-ring flatness or projectivity assumption on the pushforward is added.

## Verification and remaining boundary

Five production modules and one focused audit have matching source/import/artifact receipts. Seventeen complete named types and axiom closures use only `propext`, `Classical.choice`, and `Quot.sound`. Compiler limits are unchanged.

- [Evidence manifest](../verification/s6-coefficient-frames-20261004/manifest.json)
- [Complete focused types and axiom closures](../verification/s6-coefficient-frames-20261004/type-axiom-audit.log)

This closes the concrete same-open equation/source/coefficient frame-change gate. The underlying source and coefficient restriction squares are checked, but their induced cross-ring Ext comparison still needs the actual scalar-extension section maps and `extMk` exact-functor naturality. Those pending proofs are not included as accepted sources here.

The global total comparison, derived Serre assembly and canonical integral determinant transport remain open. The trace direction stays G_F to D_N(P); the negative transpose and degrees N-1,N are retained. This update does not claim full S6, embedding independence, canonical SERRE_lambda, or a full project build.
