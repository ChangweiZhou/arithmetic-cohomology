# Actual finite model Serre comparison

2026-10-05 UTC. Branch `iteration-10-sparkie-s6-serre-lambda`.

The actual global finite-model Serre comparison is now kernel-checked. It is a quasi-isomorphism from the independently constructed geometric target's finite projective model to the full shifted dual of the original source model. Its construction uses the original geometric restriction maps, the genuine Čech total, and the previously checked residue trace. **Full S6 remains open** at codifferent trace compatibility, canonical integral determinant transport, and the remaining model/coherence obligations.

## Checked endpoint

For the supplied LCI projective flat relative curve `C` and locally rank-one module sheaf `L`, let `c = C.codimension` and `N = C.dimension`, with the original relation `c + 1 = N`. The independent geometric target is the existing `arithmeticSerreTarget C L hL`, built from `omegaAdj` and the inverse of `L` for this chosen embedding.

`arithmeticS3BSerreFiniteComparison C L hL` is an actual chain map

```text
arithmeticSerreTranslatedModel C L hL
  → dualCx (arithmeticCommonModelComplex C.toProjectiveFlatRelativeCurve L hL) N.
```

`arithmeticS3BSerreFiniteComparison_quasiIso` proves this map is a quasi-isomorphism. The source is the original target model translated into degrees `c,c+1=N`, with its unchanged differential. The target is the original full shifted dual of the source model. No homology group is replaced by its torsion-free quotient.

The hypotheses are the existing `LCIProjectiveFlatRelativeCurve` and `LocallyRankOne` data. The arithmetic wrapper derives the needed finite-presentation instance from them. There is no supplied Serre compatibility, trace equivalence, or desired quasi-isomorphism premise at this endpoint.

## Actual construction and normalization

The construction uses the canonical truncation span `T → D` and `T → single(c,H)`. Both arrows are checked after evaluation on every affine open and every nonempty standard intersection, including `c=0`. The finite Čech filtration of the actual mapping cone proves that their genuine total maps are quasi-isomorphisms. The differential remains `d_Cech + (-1)^p d_sheaf`; every original resolution column is retained.

`s3bSerreDualTotalIso` identifies the original all-column `G_F` with the actual total of the extended dual sheaf complex. Its column signs are prescribed by `s3bDualColumnSign`; the original Laurent coefficient is recovered exactly by `s3bSerreDualTotalIso_original_coefficient`. `serreCechSingleIso` identifies the other total with the original target Čech complex extended along `q ↦ c+q`, with the original differential and `singleObjXSelf` normalization.

The target finite projective model is K-projective. Its original augmentation lifts through the checked right roof arrow, with an actual chain homotopy witnessing the triangle. Composing that lift with the left roof arrow and the unchanged `arithmeticS3BFiniteTrace` gives the displayed finite-model map. `s3bSerreFiniteComparison_lift_independent` proves that every compatible lift through this fixed roof gives the same chain-homotopy class.

The independently checked `s3bSerreCycleMap_column_generator` sends the prescribed column-normalized original equation generator to coefficient `1` in the original target frame. Thus both actual signs cancel without an unspecified residual unit. `twoTermHomOfCochainMap_isQuasiIso` also provides the thin passage from a literal two-term categorical map to the existing bijective kernel/full-cokernel interface; it does not remove cokernel torsion.

## Verification

Pinned toolchain: Lean `4.28.0`; Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

The final finite-model source passed at `2026-10-05T01:33:27.491354Z` with an empty log. The named audit passed at `2026-10-05T01:36:15.217329Z`; it printed the concrete endpoint types and all 24 named axiom closures below. Every closure contains only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or custom axiom occurs.

The accepted cohort has 18 modules: 12 fresh post-recovery checks and six unchanged previously accepted tuples restored with exact source, recursive input, and artifact hashes. The older six are not relabelled as new checks. All 18 tuples were reverified against the current files before publication. The exact receipt copies, audit output, and cohort manifest are under `verification/serre-finite-model-20261005/`.

| Module | Source SHA256 | Accepted UTC |
| --- | --- | --- |
| `S3BSerreFiniteModelAudit` | `541071fbe75a42dd3228b6365e576179f2072dbbe23a4b40e3c28cac609cdd6c` | `2026-10-05T01:36:15.217329+00:00` |
| `TwoTermCochainExtraction` | `fbd4aae7ceae336cdfecf73f78637c5bab814c18a0509d447be378f9c7c5ade4` | `2026-10-05T01:26:11.806016+00:00` |
| `S3BSerreGeneratorNormalization` | `dda172b0be48487c105139ab3214ef911c780bcd56149dbb9876837f5497122c` | `2026-10-05T01:23:50.809264+00:00` |
| `S3BSerreFiniteModel` | `bf1e0da48ef56a298000c87996d48354a24dc3c6adfc22b2ed28bb0a26f4be80` | `2026-10-05T01:33:27.491354+00:00` |
| `S3BSerreDualTotalComparison` | `46a66b1dab4df9bb9ef58ac7a3550210ae7065ffaea0185c9db259c5aa70d62b` | `2026-10-05T01:21:20.033573+00:00` |
| `S3BSerreCechDifferential` | `9e7066e68d180c806a3b2b5490378049738cc0e9f14d83ac9ef767911e680c6d` | `2026-10-05T01:01:13.348530+00:00` |
| `S3BSerreCechComponents` | `8954444f98ad6c95b06ab9b863313ba045185c00e5c86d1c436fed57ad43c06a` | `2026-10-04T19:39:34.409604+00:00` |
| `S3BSerreCechTotal` | `89ed7e4c9533982fe868fa5362b617a2280ea88c32034be226ebc85a1796dbe7` | `2026-10-04T19:17:30.307756+00:00` |
| `S3BSerreLaurentColumns` | `98d63274b87b40f0a6489acd12006872a9303040ec3de0cb67360971bb14f1d4` | `2026-10-05T01:02:32.679934+00:00` |
| `S3BSerreCechSingle` | `a660c4036eb8a5cf2e896c4218a736ffff400df8237b88fdbc2c9b779bb8368e` | `2026-10-05T01:11:08.870669+00:00` |
| `S3BSerreCechQuasiIso` | `70775307cc85f2d85624559ae5ee43d8c808b9ff2fe59f4026d8acc2e7ae0de5` | `2026-10-05T01:18:54.199815+00:00` |
| `S3BSerreTruncationAffine` | `ad024ad860b04fd988658e6ce58762a3d12d301ee717d7dfef954e5eb91377b7` | `2026-10-05T01:04:58.194480+00:00` |
| `S3BSerreAffineHomology` | `89fef120da9d1385eadd793a1bd194411d27bfe379f0df9b022102717d088902` | `2026-10-04T19:06:53.779286+00:00` |
| `S3BSerreTruncation` | `ca0704bafe8f6b205a8956023ee2f44572e30b2c7f45eb5c55356cf48b9bfafc` | `2026-10-04T19:29:55.467987+00:00` |
| `S3BSerreTruncationCore` | `48b0973266a5d4db545b4cc28cd8b9a8b9543e3f7af365de485046185e22188e` | `2026-10-04T19:12:36.652088+00:00` |
| `S3BSerreTruncationEvaluation` | `8c0ed4a1de36ff0f8a52926f57edfd3e045ad531ca8afa5f8d168ccf51a6078c` | `2026-10-05T00:49:44.411158+00:00` |
| `S3BSerreTruncationKernel` | `f12d6c21313e5d90585a38b0167d6352c7b9fe7efcb0df7fabde0005d39c66d0` | `2026-10-04T19:25:38.247287+00:00` |
| `S3BSerreFiniteFiltration` | `2a0d13b0181e47ba750bdaf2bdb8ff2d17e3aefcf9b956fc2e70c9704d9c7641` | `2026-10-05T01:03:27.978401+00:00` |

The 24 audited names are:

- `ArithCoh.SerreLambda.serreCechTotal_d_projection`
- `ArithCoh.SerreLambda.serreCechTotalMap_projection`
- `ArithCoh.SerreLambda.serreFiniteCech_acyclic`
- `ArithCoh.SerreLambda.s3bSerreTruncationι_affine_quasiIso`
- `ArithCoh.SerreLambda.s3bSerreTruncationToSingle_affine_quasiIso`
- `ArithCoh.SerreLambda.s3bSerreTruncationι_stdInter_quasiIso`
- `ArithCoh.SerreLambda.s3bSerreTruncationToSingle_stdInter_quasiIso`
- `ArithCoh.SerreLambda.arithmeticS3BSerreCechTruncationι_quasiIso`
- `ArithCoh.SerreLambda.arithmeticS3BSerreCechTruncationToSingle_quasiIso`
- `ArithCoh.SerreLambda.serreCechSingleIso`
- `ArithCoh.SerreLambda.serreCechSingleIso_hom_f`
- `ArithCoh.SerreLambda.s3bSerreDualTotalIso`
- `ArithCoh.SerreLambda.s3bSerreDualTotalIso_normalization`
- `ArithCoh.SerreLambda.s3bSerreDualTotalIso_exterior_reversal`
- `ArithCoh.SerreLambda.s3bSerreDualTotalIso_original_coefficient`
- `ArithCoh.SerreLambda.s3bSerreCycleMap_column_generator`
- `ArithCoh.SerreLambda.serreTranslatedFiniteModel_isKProjective`
- `ArithCoh.SerreLambda.s3bSerreFiniteLift_exists`
- `ArithCoh.SerreLambda.s3bSerreFiniteComparison`
- `ArithCoh.SerreLambda.s3bSerreFiniteComparison_quasiIso`
- `ArithCoh.SerreLambda.s3bSerreFiniteComparison_lift_independent`
- `ArithCoh.SerreLambda.arithmeticS3BSerreFiniteComparison`
- `ArithCoh.SerreLambda.arithmeticS3BSerreFiniteComparison_quasiIso`
- `ArithCoh.SerreLambda.twoTermHomOfCochainMap_isQuasiIso`

## Remaining S6 obligations

1. Tensor the actual comparison with the codifferent using the genuine coefficient action, identify the resulting geometric coefficient model through its actual Čech map, and prove the field-trace/integer-codifferent square. The existing compact-cone duality and full codifferent cokernel must be retained.
2. Construct an actual canonical integral determinant-line map, with the graded sign, section independence, identity, composition, and homotopy laws. Existing Picard-class equalities alone do not supply this map.
3. Complete compatibility with the prescribed changes of finite models and the required geometric comparison data. The checked lift-independence theorem currently concerns compatible lifts through the fixed checked roof and chosen models.
4. Audit and publish the combined canonical endpoint before declaring full S6 complete or starting post-S6 work.

The pending codifferent and determinant drafts are excluded from this accepted source cohort. No intrinsic or embedding-independent identification of the chosen `omegaAdj` is asserted by this checkpoint.
