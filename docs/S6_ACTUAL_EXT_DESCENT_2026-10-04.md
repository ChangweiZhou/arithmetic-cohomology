# S6: descent of actual local Ext sheaves

The local top-Ext sheaves of the chosen regular-immersion atlas now identify compatibly with a global line. Its transition sections are glued from coordinates of actual Yoneda generators. The resulting line is compared with the existing S5B normal-determinant line, using the original global conormal frames.

## Actual descent consumer

`atlasExtDescentChartIso` identifies each original chart Ext sheaf with the restriction of `atlasExtDescentLine`. On a common ambient affine refinement, `atlasExtDescentRefinedIso` transports that map through the proved inverse of the genuine `atlasExtSourceRestriction` and the canonical restriction/pullback comparison. The checked theorem `atlasExtDescentRefinedIso_independent` says these actual sheaf isomorphisms agree for either original chart. The source is the same genuine common-open Ext sheaf.

`atlasChartExtNormalLineIso` and `atlasRefinedExtNormalLineIso_independent` then give compatible local identifications with the existing normal-determinant line. These statements use the actual coefficient restrictions previously proved from `Ext.mapExactFunctor`; compatibility is proved, rather than supplied as an extra input.

## Normalization and transition

- `globalConormalFrame_equation_coordinates` computes the actual atlas equations in the original global conormal rank frame.
- `atlasConormalFrameTransition_eq_matrix` identifies its transition matrix with the transpose of the actual equation matrix after restriction to the source.
- `atlasNormalDeterminantCocycle_equation_matrix` identifies the original S5B inverse-determinant cocycle with that equation determinant.
- `atlasExtFrameCoordinate_cocycle` retains the verified reversal sign in each genuine Ext coordinate. The common sign cancels in the transition law.
- `atlasRefinedExtSheafFrame_transition` proves a full morphism equality for the actual refined Ext frames. The scalar map is independently constructed as structure-sheaf multiplication by the actual Yoneda transition section.
- `chartRefinedFrame_transition` computes the full transition of the canonically refined frames of the glued line.
- `atlasExtTransitionSection_exists` uses the structure sheaf's existence-and-uniqueness gluing theorem on genuine common-open Ext coordinate sections. Their equality with the S5B cocycle is subsequently proved.

The geometry uses a regular-immersion atlas of a closed immersion, quasicoherence of its actual ideal sheaf, and common affine refinements. No flatness or projectivity hypothesis on an arbitrary coefficient sheaf is introduced. All codimensions, including zero, remain in the statements.

## Verification and remaining work

Twelve production modules and one focused audit have matching passing source/import/artifact receipts. The audit prints seventeen complete named types and closures; each uses only `propext`, `Classical.choice`, and `Quot.sound`. Compiler limits are unchanged. The evidence records exact completion times and hashes.

- [Evidence manifest](../verification/s6-ext-descent-20261004/manifest.json)
- [Complete focused types and axiom closures](../verification/s6-ext-descent-20261004/type-axiom-audit.log)

This closes the chosen-atlas geometric descent comparison for the actual local top Ext sheaves. Derived Serre assembly and canonical integral determinant transport, including model independence and trace compatibility, remain open. No embedding independence, canonical `SERRE_lambda`, full S6, or full project build is claimed.
