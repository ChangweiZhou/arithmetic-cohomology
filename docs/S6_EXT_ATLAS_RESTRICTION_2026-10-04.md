# S6: actual Ext restriction on the regular-immersion atlas

The genuine local Ext restriction maps now have checked sheaf realizations, proved inverses after pullback, and compatibility with the existing atlas comparisons on actual source-open refinements. The combined audit prints seventeen complete named types and their axiom closures; every closure uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Completed consumers

- `equationExtQuotientRestriction` packages the existing actual `Ext.mapExactFunctor` restriction over the actual quotient-ring map. Its quotient action is the previously proved descended action, not an action defined by a conormal frame.
- `equationExtTildeRestriction_unit` certifies that the actual tilde/pullback sheaf map has precisely that coefficient restriction as its adjunction unit. `equationExtConormalTildeIso_restriction` proves the full sheaf square with the existing Ext/conormal comparison and the every-wedge-certified dual conormal map.
- `equationExtBaseChangeIso` gives an explicit inverse of the already defined tensor map. The inverse uses genuine quotient Ext coordinates and the actual normalized Yoneda generator. `equationExtTildeRestriction_isIso` follows for the already defined sheaf map.
- The common-ideal consumers transport only along proved ideal equalities. `equationExtConormalTildeIsoAtIdeal_independent` proves that the comparison on the same genuine Ext sheaf does not depend on the regular equation presentation.
- Actual restriction between ambient affine opens is proved flat, and the actual embedding kernel maps to the actual smaller kernel. Consequently, the literal restricted atlas equations retain their regularity and generate that smaller kernel. No extra image-family regularity hypothesis is supplied.
- `atlasChartExtConormalIso_eq_fixed` proves that the common-codimension presentation is the existing atlas comparison, including its original list-length transport.
- `atlasChartExtConormalIso_restriction` and `atlasExtConormalOn_independent` establish the actual common-affine atlas square and agreement between its equation presentations.
- `atlasChartExtNormalDetSheafIso_restriction` proves the same compatibility on the original source-open sheaves, using the canonical pullback comparison and the independently constructed coefficient map.
- `atlasExtSourceRestrictionIso` equips that actual source restriction with its proved inverse.
- `atlasExtQuotientCoordinate_transition` derives the actual common-open Ext coordinate transition from the checked determinant action on the actual Yoneda generator. The common-ideal conormal coordinate formula retains the verified exterior-adapter reversal sign.

The geometric atlas results assume the existing regular-immersion atlas of a closed immersion and a common ambient affine refinement. The coefficient-map flatness needed by the algebraic Ext restriction is proved for these actual affine restrictions. No flatness or projectivity assumption on a coefficient sheaf is introduced.

## Original source-open square

For `f := X.homOfLE (i.preimage_mono h)`, the checked endpoint is:

```lean
(Scheme.Modules.pullback f).map (atlasChartExtNormalDetSheafIso A j).hom ≫
    atlasDualConormalSourceRestriction A j hV h =
  atlasExtSourceRestriction A j hV h ≫ (atlasRefinedExtConormalIso A j hV h).hom
```

Both restriction maps are independently constructed from the genuine coefficient maps and the canonical source-chart square. They are not defined by conjugating the atlas comparison. The target of the equality is the actual refined dual-conormal sheaf; identifying its frames with the existing global normal-determinant cocycle remains a separate step.

## Verification and current boundary

Thirteen production modules and one focused audit have matching passing source/import/artifact receipts. The final source-open square passed at 11:46:36 UTC and the seventeen-name audit at 12:04:56 UTC on 2026-10-04. All compiler limits were unchanged. Earlier interrupted source-wrapper attempts remain unaccepted and are not published as proof sources.

- [Evidence manifest](../verification/s6-ext-atlas-20261004/manifest.json)
- [Complete focused types and axiom closures](../verification/s6-ext-atlas-20261004/type-axiom-audit.log)

The original global conormal chart restriction gate was closed in the previous update. The current remaining geometric descent step is to identify the actual Ext transition scalars with the existing S5B normal-determinant cocycle through the original global conormal frames, then certify agreement of the proposed local descent isomorphisms through the actual `atlasExtSourceRestrictionIso` on every common affine refinement. Equality of scalar cocycles alone will not be reported as that sheaf-level descent theorem.

The derived Serre assembly and canonical integral determinant transport, including model-independence and trace compatibility, remain open. This update does not claim full S6, canonical `SERRE_lambda`, embedding independence, or a full project build.
