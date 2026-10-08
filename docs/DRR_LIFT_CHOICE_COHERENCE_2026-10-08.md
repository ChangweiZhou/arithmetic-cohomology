# DRR: independence of actual integral auxiliary lifts — 2026-10-08

This iteration closes auxiliary-lift independence in the published nonacyclic geometric insertion construction. The finite kernel model and projective embedding remain fixed. It does not assert the complete DRR theorem.

## The actual comparison

Let `E` be an actual degreewise exact two-term sequence `A → B → C`, and let `M → A` be an actual finite projective model. Write `Q = ker(d_C)`. A compatible lift consists only of actual integral maps

\[
\ell:Q\to M^1,\qquad r:Q\to B^0,
\]

with the original quotient and differential squares

\[
p_0r=Q\hookrightarrow C^0,\qquad d_Br=i_1a_1\ell.
\]

`CompatibleLift` records these raw maps and squares; it contains no quasi-isomorphism, comparison map, determinant equality or independence conclusion. `chosenLift` instantiates it with the already constructed geometric cycle lift, finite connecting block and boundary correction.

For any two such lifts `(ℓ,r)` and `(ℓ′,r′)`, exactness, projectivity of `Q` and the actual model's full integral H⁰/H¹ equivalences construct an integral map `u:Q → M⁰` satisfying

\[
d_Mu=\ell-\ell',\qquad i_0a_0u=r-r'.
\]

The proof first lifts the difference of the ambient maps through the original injection. Its differential represents the difference of the finite extension blocks. Injectivity of the original full H¹ comparison shows this block difference is a boundary, and projective lifting constructs its preimage. The remaining discrepancy is a genuine ambient cycle; the original H⁰ equivalence supplies the cycle correction.

Consequently the actual finite complexes

\[
M^0\oplus Q\xrightarrow{d_M+\ell}M^1
\]

are compared by the integral term isomorphism

\[
(a,q)\longmapsto(a+u(q),q),\qquad M^1\longmapsto M^1.
\]

The original kernel injection, quotient projection and ambient augmentation commute strictly. Kernel and middle H¹, including torsion, have not been split or discarded. Quotient H¹ vanishing is used only for the genuine middle-model quasi-isomorphism.

## Equality of normalized determinant maps

The shear's determinant is proved to be one in an arbitrary supplied generic frame of the actual integral product module. The ordered integral cone is explicitly factored into the identity cone and the degree-zero term map. Its coordinate determinant and the existing graded correction cancel exactly, even for a nonzero differential.

The strict ambient augmentation triangle invokes the existing S6 comparison uniqueness theorem. The independently normalized model determinant comparison is therefore literally the identity on its integral determinant coordinates. The canonical exact-row insertions have the same original row maps and normalization. Combining this identity with the existing comparison triangle proves

\[
\operatorname{Insertion}_{L,M\to N}
=\operatorname{Insertion}_{L',M\to N}
\]

as full integral linear equivalences, for every independently chosen finite middle model `N`. This is stronger than equality of determinant classes or equality at a chosen generic generator.

## Genuine geometric consumer

`CurveInsertionLiftCoherence` applies the comparison to the actual common Čech sequence of a projective flat arithmetic curve, a locally rank-one coefficient sheaf and a horizontal relative Cartier divisor finite flat over the arithmetic base. Its quotient projectivity, finiteness and full integral H¹ vanishing are derived by the existing geometric producer.

`curveInsertionFromLift_eq` proves every actual compatible lift gives the original `curveInsertionToModel`. `curveInsertionFromLift_targetChange` combines lift independence with the previously checked independent middle-model comparison. `arithmeticInsertion_eq_of_lift` specializes to exactly the original arithmetic S6 models, determinant lattices and insertion map.

## Exact entrypoints

- `ArithCoh.DRR.InsertionMaps.baseChange_upperShear_det`
- `ArithCoh.DRR.InsertionMaps.termIsoDetTransport_identityOne`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.correction_exists`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_augmentation`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_injection`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.comparison_projection`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.modelComparison_identity`
- `ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift.insertionToModel_independent`
- `ArithCoh.DRR.Divisor.curveInsertionFromLift_eq`
- `ArithCoh.DRR.Divisor.arithmeticInsertion_eq_of_lift`

## Remaining obligations

The finite kernel model and embedding are fixed. Independence under changing the kernel model, changes of embedding and compatible iterated geometric divisor insertions still need their own comparison proofs. This result also does not establish agreement with the earlier separately normalized H¹-acyclic geometric frontend.

Vertical divisor insertion, supported-quotient/Deligne-pairing identification, absolute global Mumford integrality/normalization and global-to-local node gluing remain open. The algebraic-to-analytic cohomology maps and analytic Dolbeault developments do not turn this integral equality into a Hermitian, Hodge or Quillen isometry. Full arithmetic DRR and the genus-three BMY upper bound are not claimed.

## Verification

The adjacent `.verification.json` and `.focused-check.txt` record the exact focused Lake target, exhaustive audit of all public/private/generated declarations in the four new implementation modules, source scan of their local import closure and unchanged source/config/compiler hashes. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. It is a focused result, not a new full repository build.

Three large geometric theorem signatures are excluded from Lean's optional library-suggestion premise index using its documented `nameDenyListExt` interface. This avoids the index exporter's fixed-heartbeat timeout. Theorems, their proof terms, kernel checks and exhaustive axiom audit are unchanged; no proof-checking or declaration-audit filter is disabled.

The focused gate passed on 2026-10-08: **8,487 Lake jobs**, **81 declarations** across the four new implementation modules (16/48/11/6), and only the three standard Lean axioms. The 462-file local import closure passed the placeholder/new-axiom scan. Source, configuration and compiler-chain hashes remained unchanged during the gate.
