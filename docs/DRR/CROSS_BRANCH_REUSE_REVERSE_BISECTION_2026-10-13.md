# DRR cross-branch donor-first reverse-bisection audit — October 13, 2026

Repository: ChangweiZhou/arithmetic-cohomology. Baseline DRR head b08795abfade68d08201b2db09e574855682fc88; potential donors Mumford 38fc7f936a696a9a222abcef37d13244eb10b58b, Faltings 6f975fc5997edbe8b0d43306c29d0d05cac147a7, Jorgenson d9cd5abd8bc95765df127b7de4faa3d888089aac, Wentworth 0555fd026df611c2a30a012ac9dac4df0369fe83 and main ebf5dd54181dd79c9b51484058c8e41057255f02. Parshin not audited. No merge or Lean/CI performed for this audit.

## Reverse dependency scan, from final DRR to first unavailable original producers

- Final arithmetic degree / Noether -> original Mumford section and vertical orders -> original Deligne/Quillen same-map norm -> Serre/GAGA and the original arithmetic determinant/isomorphism.
- Original integral CUBE/VAR -> equality of the TWO published nonacyclic E/F and F/E arithmeticTwoStageInsertion maps -> two true supported rowDeterminantMap factorizations and graded/Koszul quotient permutation -> already sourced DRR original double-supported S6 and finite graded determinant models.
- Universal application to every line -> genuine global horizontal moving/two-effective-Cartier presentation OR a vertical-supported derived CUBE preserving torsion. Existing finite-flat horizontal cases are not enough.

## Explicit donor search and required adapters

| Gap | Existing donor declarations/files | What remains |
|---|---|---|
| D1 moving/presentation | Faltings original horizontal/vertical stalk construction and main relative RR, plus DRR existing horizontal presentation | Actual all-line moving theorem or integral vertical supported CUBE; a vertical component is not a finite-flat horizontal divisor. |
| D2 original two-order exchange | DRR already has OriginalDoubleSupportedBothShortExact, OriginalDoubleSupportedS6Exact, OriginalDoubleKernelExchange, OriginalFiniteGeometricGradedDeterminant and R32 OriginalTwoOrderIndependentTargetDeterminant. DRR SquareZeroIntegralDeterminantScalar had a focused successful source/axiom check (commit b08795ab). Faltings original two-point O(p) and Green insertion are potential adapters. | The two literal supported row determinant transport diagrams, exact Koszul swap, published two-stage insertion equality, then integral CUBE/VAR and geometric presentation/base-change. None follows from scalar det(1+S)=1 alone. |
| D3 intrinsic geometric Serre | Mumford branch has eight ArithmeticOriginalTopExt* modules in RequestProject/SerreLambda, including ArithmeticOriginalTopExtGeometricTrace and ArithmeticOriginalTopExtSerreDeterminant, not present on DRR. Faltings has Theorem1ActualAnalyticSerreGaga, also absent on DRR. | Recover/validate donor dependency closures, identify original intrinsic dualizing and cup/residue trace, and prove the exact H0/H1 GAGA and integral determinant comparison. Mumford source itself says absolute intrinsic trace remains open. |
| D4 Quillen/Bott-Chern | Jorgenson original elliptic spectral/eta source; Wentworth real Haar jump and graph source; Faltings Green and determinant metric source | Original cohomological Quillen norm, anomaly for the SAME curve, bundle and metric. No donor asserts this final equality. |
| D5 2pi, sign and orientation | Jorgenson eta/Kronecker, Wentworth normal/jump, Faltings first Green jet, Mumford oriented Serre trace | One same-map normalized comparison; do not replace the original metric by a freely chosen scalar. |
| D6 numerical Noether | Mumford DRR/Noether/MumfordIntegralNodeDescent with original_mumford_of_cotangent_node_orders; main DRR/Noether/NodeCokernelBranchSwapDeterminant; DRR NodeArithmeticDegree | Actual original Mumford generic section and own vertical node orders, metric comparison, original degree formula. Existing descent is conditional on the source section/order inputs. |
| D7 certification | Main checked arithmetic bridge records; narrow DRR checked square-zero scalar | Selectively reconcile divergent branch imports, compile original receiving targets, inspect axioms and full dependency closure. |

### Import boundary found directly in source

- ArithmeticOriginalTopExtGeometricTrace is absent from DRR and directly imports ArithmeticOriginalTopExtSerreDeterminant, also absent.
- MumfordIntegralNodeDescent is absent from DRR and directly requires Mumford/CriticalPathScalarRigidity, also absent.
- main NodeCokernelBranchSwapDeterminant is absent from DRR and needs the missing NodeCokernelBranchSwap.
- Faltings Theorem1ActualAnalyticSerreGaga has direct project dependencies already on DRR, but this does not establish its transitive correctness or remove its conditional geometric requirements.

## Deduplicated post-integration obligations and iteration estimate

Count ten substantive interface/program units: (1) all-line moving/vertical CUBE; (2) supported-row determinant comparison; (3) graded Koszul/strict normalization and E/F–F/E original equality; (4) global integral CUBE/VAR and presentation/base change; (5) original intrinsic geometric trace; (6) H0/H1 GAGA and determinant normalization; (7) Quillen/Bott–Chern; (8) shared archimedean constants; (9) original Mumford/Noether degree; (10) transitive Lean acceptance. These are **not** ten lemmas, and no donor produces the complete DRR theorem yet.

Estimated after **successful selective donor integration**, including needed adapters and certification: **35–60 focused iterations (point estimate 45)** for the full DRR endpoint. Algebraic CUBE/RR alone is a narrower target. High uncertainty due to uncompiled D2 R32 receiving code, D1 moving and D4–D6 original analytic geometry. Do not extrapolate the 32 source-writing rounds into a theorem-completion rate. No changes to proof modules are made by this audit.
