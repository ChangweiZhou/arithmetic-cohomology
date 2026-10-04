# Actual regular-equation change of equations

Verified on 2026-10-04. This report concerns the local equation-change result; it does not claim completion of global S6.

## Proved result

Let B be a commutative ring, let f and g be ordered regular equation families of the same length n, and let A be any n-by-n coefficient matrix satisfying g_i = sum_j A_ij f_j. No invertibility of A is assumed.

The matrix defines the canonical quotient map u : B/(g) → B/(f). For the existing actual Yoneda top-Ext generators, the implemented theorem `ArithCoh.SerreLambda.ExtEquationChange.equationExtTopGenerator_matrix` proves

`(Ext.mk₀ u).comp (equationExtTopGenerator f hf) (zero_add n) = A.det • equationExtTopGenerator g hg`.

This includes n = 0 through the actual Ext⁰/Hom branch. In positive codimension, `equationTopExtMap_matrix` also proves naturality of the actual top-cochain-to-Ext map, not only an equality chosen between generators.

## Construction and orientation

- The existing `EquationTerm`, `equationDifferential`, augmentation, images, syzygies, and Yoneda normalization remain unchanged.
- `equationExteriorEquiv` identifies every existing term with the corresponding actual exterior power. Its recursive step is `(x,y) ↦ Λj(x) + e_last ∧ Λj(y)`, where j appends a zero last coordinate.
- The inverse is explicit: project away the last coordinate, and project after actual Clifford/exterior contraction by the last-coordinate functional. The equivalence is proved by exterior-algebra generator induction.
- `equationExteriorEquiv_differential` identifies the actual existing differential with contraction by the equation functional. In particular, the existing negative lower cone term is retained.
- `equationExteriorEquiv_top` derives the factor `(-1)^(n*(n-1)/2)` between the recursive top vector and the increasing-order basis wedge. The sign is proved from repeated left insertion and exterior anticommutativity.
- The actual coefficient map sends e_i to the i-th row of A, so its column-convention matrix is Aᵀ. Its exterior powers are transported back through the proved adapter. `equationComparison_differential` proves the chain-map square and `equationComparison_topGenerator` proves multiplication by det A on the original top generator.
- The canonical quotient augmentation and this concrete comparison instantiate the separately verified `EquationYonedaNaturality.lean` retained-row theorem. No rank-only Ext transport or transition hypothesis is substituted for that proof.

On equal-ideal overlaps, the direction of the displayed equation is the expected inverse-determinant change of generators: u*gen_f = det(A) gen_g. Identification with the existing geometric conormal frames and restriction maps is a separate gluing step.

## Regression checks

`ExtEquationChangeRegressions.lean` verifies empty-equation and hypersurface top normalization, the minus sign for two equations, and the actual hypersurface fundamental-class coefficient law. These are local algebra checks; no new global P¹ trace-normalization theorem is claimed here.

## Verification

All nine sources below have focused passing receipts matching their current hashes. The ten-declaration `ExtEquationChangeAudit` additionally passed, with every audited declaration depending only on `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorryAx` or added axiom in that audit. This is focused verification, not a full-project rebuild.

- `RequestProject/SerreLambda/ExtEquationChangeAdapter.lean`
  - SHA256: `708e76a954380ee91d95b2c97004e0394494599ef6589ad94b77f5853a0939f0`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeAdapter-20261004T033047.json`
- `RequestProject/SerreLambda/ExtEquationChangeAudit.lean`
  - SHA256: `fc5a2a5a2c062957e2960090092639979767b6712091339136ff5e570017c180`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeAudit-20261004T034653.json`
- `RequestProject/SerreLambda/ExtEquationChangeContraction.lean`
  - SHA256: `3dbb2d277fc7bb7580ccfdea5ee4f4dd38e927f5084dfb5eaa887409847384f7`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeContraction-20261004T031436.json`
- `RequestProject/SerreLambda/ExtEquationChangeExteriorSplit.lean`
  - SHA256: `a9cd39a1a2bbb6b94bbe037b41b620e6119fd8a2d21a142f7293556484f30d6a`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeExteriorSplit-20261004T032001.json`
- `RequestProject/SerreLambda/ExtEquationChangeFundamentalClass.lean`
  - SHA256: `f5ce2e6cde0111347012a4020bbd06eb48b458756feb2d4a11abb477eed5d9bf`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeFundamentalClass-20261004T034259.json`
- `RequestProject/SerreLambda/ExtEquationChangeLowDegrees.lean`
  - SHA256: `1116f367ef56edb4d9b7d158a904b3c7a92e8eeb258f85b6fff7c44930404e3b`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeLowDegrees-20261004T030322.json`
- `RequestProject/SerreLambda/ExtEquationChangeMatrix.lean`
  - SHA256: `1f0aff0da3069e37260847067af728debd9895b4f6c67edb306c4c1793e1d86f`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeMatrix-20261004T034105.json`
- `RequestProject/SerreLambda/ExtEquationChangeOrientation.lean`
  - SHA256: `0676858a6a990e15d380e4b30b25f19248e11dbcf5e9066d1173d322f7ee248a`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeOrientation-20261004T033644.json`
- `RequestProject/SerreLambda/ExtEquationChangeRegressions.lean`
  - SHA256: `ad2bebd10e4958af946b887d08011cf4110ffee5732badde82d60e3efae836d3`
  - Passing receipt: `verification/focused-runs/ExtEquationChangeRegressions-20261004T034504.json`

## Remaining scope

The separate localization work has its own verification status. This report does not establish the exact-functor Ext-class compatibility needed to finish localization, the restriction-compatible local-to-global Ext identification, gluing to the existing normal-determinant line, or the resulting global normalized adjunction/trace and Serre-duality conclusions. Embedding independence and later Mumford/CUBE/VAR work are outside this result.
