## 2026-10-17 15:46 UTC: point-twisted residue normalization corrected and focused-checked

The formal residue interface now normalizes `(omega tensor O(P))|P`, expressed
as `fibScale (S.omega + P) P = 1`, rather than `omega|P`. Its checked
multiplicative consequence is `fibScale S.omega P * fibScale P P = 1`;
the additive consequence is `greenPair S.omega P + greenPair P P = 0`.
Neither individual pairing term is forced to vanish.

The exact corrected producer and its eight-name focused audit passed; all
eight reports use only propext, Classical.choice and Quot.sound. The broader
MuseMetricNormalizationGateAudit has only an explicitly UNCOMPILED/NOT EXECUTED
compatibility update for the changed names. Its older output is not reused as
validation of the updated file. The checked producer retains its historical
pre-compilation comment to preserve the exact source hash; the dated scope
note explains the later successful checks.

This corrects a conditional statement. Actual residue construction/isometry,
canonical metric/measure and self-intersection realization, original
determinant comparison and arithmetic RR remain open. The earlier formal
metric checkpoint is superseded only for this residue statement and its
consequences. The protected hostile-bisection memo is unchanged, and the
previous ledger follows byte-for-byte. No whole-branch or CI pass is claimed.

See the [dated scope note](Faltings/POINT_TWISTED_RESIDUE_NORMALIZATION_CHECKED_2026-10-17.md)
and [source-bound receipt](../verification/faltings-point-twisted-residue-20261017/CHECKED_RECEIPT.json).

---

## 2026-10-17 01:08 UTC: canonical global ideal base-change map checked; IsIso remains open

For a genuine commutative square, the actual immersion-ideal kernels now have
a checked global pullback map, constructed by kernel preservation and the
pullback/pushforward adjunction. Its inclusion-normalization equation and
uniqueness are proved. The map specializes to the original horizontal meeting
and original full vertical fibre, with a checked native affine one-tensor
formula on the adjoint side.

This closes construction and normalization of the global map. It does not
prove that the map is an isomorphism. Transport of the adjoint-side tensor
formula to the restricted pullback sheaf, global IsIso, and identification of
the original-surface Cartier positive twist remain separate open steps.
No flatness, reducedness, local-isomorphism or desired-IsIso premise is added.
The original full fibre is retained. Individual-component/cycle comparisons,
actual-H0/canonical-volume obligations and full arithmetic RR remain open.

One producer and its exact four-name audit passed; each audited theorem uses
only propext, Classical.choice and Quot.sound. Four earlier failed checks and
their source/setup evidence are preserved by hash. All 39 dependency sources
already match this branch; no dependency or compatibility files are recopied.
The [hostile-bisection memo](FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md) is
unchanged. See the [dated scope note](Faltings/ORIGINAL_IDEAL_BASE_CHANGE_MAP_CHECKED_2026-10-17.md)
and [compact receipt](../verification/faltings-original-ideal-base-change-map-20261017/CHECKED_RECEIPT.json).
Earlier entries below remain chronological history.

---

## 2026-10-17 00:25 UTC: checked determinant normalization and reciprocal-integral bridge

Two analytic modules and their focused two-declaration audits are checked.
For a finite orthonormal family of actual complex L2 functions on a
sigma-finite measure space, the squared evaluation determinant is integrable
over the actual r-fold product measure and its integral is r!, including r=0.
This normalization is proved from one-point Gram identities; it is not an
assumed determinant-integral conclusion.

The separate reciprocal lemma derives the actual Bochner integral
`integral(v^-1 * W) = pi^r / V` from an explicit denominator-cleared
pointwise identity, positive V, integrable D with integral r!, and v nonzero
almost everywhere. For a probability measure, positive c and B, residual
lower bound `c <= v` and ordered Green-product upper bound `W <= B`, it
proves the correctly directed lower bound `c * pi^r / B <= V`.
These geometric/analytic inputs remain explicit; no desired volume bound
is assumed. The two generic modules are not yet an original-geometry join.

The sources retain historical pre-check “UNCOMPILED SOURCE CANDIDATE”
comments unchanged. Dated executed terminals and independent acceptance
supersede those comments for these exact source hashes only. Both successful
producer/audit checks and the two earlier normalization failures are pinned
in the receipt.

**T04 and T05 remain open in full.** Actual-H0 specialization, global
Hermitian/frame and determinant-volume identifications, canonical metric/
measure, and the original pointwise geometric identity are still required.
No uncompiled H0, volume, Bergman or ideal candidate is included.
The [hostile-bisection memo](FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md)
is preserved unchanged. Full arithmetic Riemann–Roch is not complete.

See the [checked note](Faltings/SECTION3_DETERMINANT_INTEGRALS_CHECKED_2026-10-17.md)
and [dated receipt with exact audit logs](../verification/faltings-section3-determinant-integrals-20261017/CHECKED_RECEIPT.json).
Earlier ledger entries below remain chronological history.

---

## 2026-10-16 23:52 UTC: checked compact-chart multiplier prerequisite; T04 remains open

The adapted `ChartL2CompactMultiplier` producer and its five-declaration axiom
audit passed. The actual operator is multiplication by the compact-carrier
indicator coefficient on complex L2. Its almost-everywhere formula, support
property and reciprocal recovery retain their existing public signatures.
The implementation now uses existing `MemLp.mul'`, `toLp` and the Lp norm
bound in place of the unavailable packaged `holderL` owner. This closes that
local compatibility blocker without a general Hölder reproof or added
hypotheses. “Compact” describes the carrier, not operator compactness.

Ten existing analytic dependency modules also have dated, independently
executed producer qualifications; their sources are byte-identical to this
branch and are not recopied. The receipt records those qualifications without
claiming a full branch build or axiom audits of every declaration in them.

**T04 remains open.** This prerequisite does not construct or normalize the
measured L2 unit ball in actual finite-dimensional H0, its determinant volume
form, or the canonical Arakelov measure. The separate ActualH0Volume draft
remains local and uncompiled and is excluded. The T01/T02 metric/measure and
C01–C03 analytic obligations in the [hostile-bisection memo](FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md)
are unchanged. Arithmetic Riemann–Roch is not complete.

See the [checked note](Faltings/CHART_L2_COMPACT_MULTIPLIER_CHECKED_2026-10-16.md),
[compact receipt](../verification/faltings-chart-l2-compact-multiplier-20261016/CHECKED_RECEIPT.json)
and [exact audit output](../verification/faltings-chart-l2-compact-multiplier-20261016/ActualH0ChartL2CompactMultiplierAudit.log).
The memo/provenance commits through `eeeca68804fab256a4313b497b3be1b373958501`
are preserved. Earlier ledger entries below are chronological history.

---

## 2026-10-16 22:35 UTC: common-frame positive cancellation and full-fibre Euler increment checked

For the actual full-fibre meeting ideal I_W and genuine LocallyRankOne L, the existing commonFrames inverse construction now gives a checked positive line P. Its literal restriction-unit kernel cancels to L, with the actual inclusion equal to the specified native ideal multiplication composite. These constructions work at any original base point.

At a height-one prime, native kappa(v)-linear cohomology equivalences transport both H0 and H1. The checked difference chi(P) - chi(L) equals the complete nonreduced meeting sum of original surface local intersection lengths times original surface residue-field degrees, with the already-finite extended-natural sum converted to an integer. Both H1 terms are retained. No H1 vanishing, Euler formula hypothesis, singleton support, reducedness, extra atlas or residue-flatness premise is introduced.

This supersedes the preceding open positive-cancellation/Euler-transport item for this actual common-frame positive line. It does not yet identify P with pullback of a globally specified original-surface Cartier positive twist. Native ideal base-change with inclusion compatibility and the inverse/pullback comparison remain distinct. Individual-component/cycle comparison, global arithmetic RR and metric comparisons remain open.

Producer source 364022f1 and unchanged audit 74236817 passed; the six-name audit reports only standard axioms. The first native-alias normalization failure and its source/setup/log evidence are preserved. The repair only inserts two typed change steps at h0/h1, retaining statements, native actions and the default heartbeat. All 211 dependencies are byte-identical remotely; no dependency or compatibility facade changes are included.

See [the checked note](Faltings/ORIGINAL_POSITIVE_MEETING_EULER_CHECKED_2026-10-16.md) and verification/faltings-native-positive-meeting-euler-20261016/. Older entries remain below as history and are superseded only to the extent stated above.

## 2026-10-16 22:15 UTC: actual full-fibre ideal tensor and native kernel inclusion checked

The exact actual meeting map a : W = E_v → X_v now has a checked I_W ⊗ L ≅ twistDown a L for genuine LocallyRankOne L. The comparison followed by the literal restriction-kernel inclusion equals original ideal multiplication; on pure section tensors i ⊗ s the action is the included ideal section acting on s. The native action and pure-section formula require no LocallyRankOne premise. Here v is any original base-scheme point. No global pure-tensor surjectivity, residue-flatness or reducedness is assumed.

This supersedes the preceding open tensor/inclusion-identification item for the same full-fibre kernel. The preceding line-property/weighted Euler result retains both H1 terms. Positive-twist cancellation and its Euler transport, individual-component/cycle comparisons, global arithmetic RR and metric comparisons remain open; the full fibre is not silently replaced by an individual component.

Producer source 7337761f and audit cea13da9 passed unchanged; the four-declaration audit reports only standard axioms. The first driver-path preflight stopped before staging/setup/compiler; its control-path-only repair and all original evidence are preserved. No whole-branch build is claimed.

Dependency integration preserves the entire prior F TensorIso proof block and relocates five byte-identical scalar/frame declarations to the exact checked DRR TwistTensorCore from commit 8509f441. TwistTensorFrameCore is now an explicitly UNCOMPILED import-only compatibility facade; it is excluded from the checked receiver claim. No public name is deleted. The stale source-only header in the exact checked donor does not override its successful receipts.

See [the checked note](Faltings/ORIGINAL_HORIZONTAL_MEETING_TENSOR_INCLUSION_CHECKED_2026-10-16.md) and verification/faltings-native-meeting-tensor-inclusion-20261016/. Older dated entries below are retained as history and are superseded only to the extent stated above.

# Current update: 2026-10-16 20:24 UTC

The [checked kernel-line/Euler join](Faltings/ORIGINAL_VERTICAL_FIBRE_KERNEL_LINE_EULER_CHECKED_2026-10-16.md) proves that the literal twistDown kernel of L → a_*a^*L is LocallyRankOne and pairs this with its existing complete nonreduced weighted Euler increment on the full vertical fibre. The carrier, adjunction unit and native scalar actions are unchanged; both H1 terms remain. The new line property is derived from the actual meeting ideal and accepted local-frame kernel comparisons.

One new checked producer, its four-report audit and three unchanged accepted donor sources form this checkpoint. The donors provide canonical kernel restriction and local-frame arguments; no tensor-identification owner or substitute implementation enters the active closure. The actual ideal and Euler kernel line-property gaps are now closed.

The next identification remains I_W ⊗ L ≅ ker(L → a_*a^*L), compatible with actual ideal multiplication and kernel inclusion on the same W = E_v and X_v. Tensor identification, positive-twist cancellation and global ideal-pullback gluing are not proved here. No identification with an individual-component insertion carrier is made.

Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global RR, intrinsic constant-field degrees, higher vanishing and actual determinant/analytic metrics remain separate obligations. No full arithmetic RR, whole-branch build or CI pass is claimed. The previous register follows byte-for-byte.

---

# Current update: 2026-10-16 20:12 UTC

The [checked local-frame theorem](Faltings/ORIGINAL_HORIZONTAL_MEETING_LOCAL_FRAMES_CHECKED_2026-10-16.md) proves LocallyRankOne for the ideal sheaf of the actual horizontal/full-fibre meeting m : E_v → X_v. The only inputs are the existing C, relative effective Cartier divisor E, and any arithmetic-base point v. Local frames are derived from the accepted native affine kernel comparison, affine tilde/pullback transport, isoSpec descent and E.cartier. No local-rank-one hypothesis, residue-field flatness or reducedness is added.

One checked producer and its exact four-report audit form this checkpoint. The first producer failure is retained; the only source repair adds the local fibre-map abbreviation j to an existing simp-only list. Native actions, public statement, imports, hypotheses and heartbeat settings are unchanged. This closes the actual meeting-ideal local-rank-one gap recorded in the preceding affine-kernel checkpoint.

Global gluing/naturality of the ideal comparison and identification of the Euler restriction kernel with the intended Cartier/invertible twist remain open. The full-fibre Euler/global weighted-sum identity is unchanged, and no identification with an individual-component insertion carrier is made.

Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global RR, intrinsic constant-field degrees, higher vanishing and actual determinant/analytic metrics remain separate obligations. No full arithmetic RR, whole-branch build or CI pass is claimed. The previous register follows byte-for-byte.

---

# Current update: 2026-10-16 19:56 UTC

The [checked native affine meeting-kernel comparison](Faltings/ORIGINAL_HORIZONTAL_MEETING_AFFINE_KERNEL_CHECKED_2026-10-16.md) identifies, on every affine surface open U, the actual full-fibre meeting kernel with B ⊗_S the original horizontal ideal chart. Its inverse retains the actual inclusion b ⊗ i ↦ b * j.app(U)(i), with native section maps and the original B-action. The required quotient flatness is derived from E.flat; no residue-field flatness or reducedness premise is added.

One checked producer and its exact four-report audit form this checkpoint. The initial failed attempt and minimal proof repairs remain pinned; the public signatures, imports, assumptions and heartbeat settings are unchanged. The native affine comparison and inclusion formula supersede those specific gaps in the preceding Cartesian checkpoint.

Local rank one still requires chartwise tilde/local-frame transport. Global ideal-sheaf gluing/naturality and the Cartier/invertible-twist identification of the Euler restriction kernel remain open. The earlier full-fibre Euler/global weighted-sum identity is unchanged, and its carrier is not identified with an individual-component insertion carrier.

Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global RR, intrinsic constant-field degrees, higher vanishing and actual determinant/analytic metrics remain separate obligations. No full arithmetic RR, whole-branch build or CI pass is claimed. The previous register follows byte-for-byte.

---

# Current update: 2026-10-16 19:38 UTC

The [checked actual Cartesian comparison](Faltings/ORIGINAL_HORIZONTAL_VERTICAL_MEETING_CARTESIAN_CHECKED_2026-10-16.md) proves that the existing horizontal meeting W = E_v, with its literal maps, is the scheme-theoretic pullback E ×_X X_v. The canonical comparison isomorphism preserves both original projections to E and the full vertical fibre X_v. The theorem holds for any point of the arithmetic base and retains nonreduced scheme structure; it adds no residue-field flatness or reducedness premise.

One checked producer and its exact four-report audit form this checkpoint; both passed on the first attempt. The geometric Cartesian square is now available for the native ideal comparison. The native affine kernel/tensor equivalence, its actual inclusion formula, local rank one of the meeting ideal, and identification of the Euler restriction kernel with the desired Cartier/invertible twist remain open.

The earlier full-fibre Euler/global weighted-sum identity is unchanged. Individual-component zero-scheme/cycle comparison, component curve-RR and adjunction, principal-divisor/global RR, intrinsic constant-field degrees, higher vanishing and actual determinant/analytic metrics are still separate obligations. No full arithmetic RR, whole-branch build or CI pass is claimed.

The previous register follows byte-for-byte; only the Cartesian geometric-square gap is superseded here.

---

# Current update: 2026-10-16 19:18 UTC

The [checked full-fibre Euler weighted-intersection identity](Faltings/ORIGINAL_VERTICAL_FIBRE_EULER_WEIGHTED_CHECKED_2026-10-16.md) proves `χκ(v)(L) − χκ(v)(kernel of the actual restriction unit) = integer(toNat(complete nonreduced local weighted sum))` for genuine locally rank-one `L` on the full scheme-theoretic vertical fibre `X_v`. The actual `a : W = E_v → X_v` is proved closed and exactly over the base, aligning the coordinate scalar actions. The weighted extended-natural sum equals a finite coordinate-algebra finrank, so the conversion to an integer loses no multiplicity.

The same-scheme Euler/global-sum join is now closed on the full fibre. It is obtained by a new full-fibre Euler proof, without identifying `W` with the earlier individual-component zero scheme. Both H1 terms remain; properness constructs the finite affine atlas from local rank one, and the canonical exact row derives kernel H0/H1 finiteness. Only the finite supported quotient has vanishing H1. No fibre H2-vanishing or kernel-line premise is added.

One checked producer and its exact four-report audit form this checkpoint. The initial hidden-Algebra rewrite failure is retained; the minimal repair transports the dependent quotient-H0 type along the proved over-base equality without changing native actions. Identifying the restriction kernel with the intended Cartier/invertible twist, the separate individual-component cycle/zero-scheme comparison, component curve-RR and adjunction, principal-divisor/global RR assembly, intrinsic constant-field degrees, higher vanishing and actual determinant/analytic metrics remain open. The blocked vanishing route and earlier uncompiled compatibility facade are unchanged.

The previous register follows byte-for-byte. Its full-fibre Euler-join gap is superseded only in the precise scope above. No whole-branch build or CI pass is claimed.

---

# Current update: 2026-10-16 18:59 UTC

The [checked nonreduced global weighted sum](Faltings/ORIGINAL_MEETING_GLOBAL_WEIGHTED_SUM_CHECKED_2026-10-16.md) proves that the independent `κ(v)`-dimension of `Γ(W,O_W)` equals the sum over all actual meeting points of original surface local intersection lengths times original surface residue-field degrees. Here `W` is the horizontal Cartier scheme meeting the full vertical fibre. The Artinian section ring is decomposed into all localizations, then identified with actual stalks; literal germ-map base-field linearity is proved. Nilpotents and all support points are retained, with no reducedness or singleton-support assumption.

The global nonreduced support-sum gap is therefore closed for this actual full-fibre meeting `W`. A precise scheme-matching obligation remains before the Euler join: the previously checked insertion uses a finite closed `Z` on an individual original vertical component `D`, whereas this `W` meets the full vertical fibre. The two are not identified without proof, and this result is not silently substituted for the component's `Γ(Z,O_Z)`.

One checked producer and an exact five-report audit form this checkpoint. The initial private-helper visibility and outer-let rewrite failure is preserved; the accepted repair only inlines the finite-point proof in the public signature and makes the germ-map goal explicit. Cartier/inverse-ideal kernel identification, the remaining cycle/intersection and principal-divisor comparisons, global RR, intrinsic constant-field degrees, component higher vanishing, geometric adjunction and actual determinant/analytic metrics remain open. The blocked vanishing route and earlier uncompiled compatibility facade are unchanged.

The previous register follows byte-for-byte. Earlier broad global support-sum gap prose is superseded only for the actual `W` above. No whole-branch build or CI pass is claimed.

---

# Current update: 2026-10-16 18:42 UTC

The [checked original surface residue-degree local formula](Faltings/ORIGINAL_MEETING_SURFACE_RESIDUE_DEGREE_CHECKED_2026-10-16.md) proves `(dimκ(v) B : ℕ∞) = original surface local intersection length * ([κ(x) : κ(C.f x)] : ℕ∞)` for the actual horizontal–vertical meeting stalk `B`. The literal immersion stalk map is proved surjective, its residue-field map is bijective, and native finite-field cardinality formulas identify the two extension degrees numerically. Both degrees retain their native geometric scalar actions; no new scalar-intertwining equivalence is claimed.

This supersedes the preceding unresolved numerical meeting-versus-surface residue-degree factor for this exact local formula. The global nonreduced support decomposition and dimension sum remain open: nilpotent multiplicities must be preserved, and neither reducedness nor singleton support nor global sections equal to one stalk is assumed. No base-residue-field algebra is imposed on the original surface stalk.

One checked producer and its four-report audit passed on the first attempt. Joining the global weighted sum to the checked coordinate-algebra Euler identity, the Cartier/inverse-ideal kernel identification, cycle/intersection and principal-divisor comparisons, global RR, intrinsic constant-field degrees, component higher vanishing, geometric adjunction and actual determinant/analytic metrics remain separate obligations. The earlier uncompiled compatibility facade is unchanged.

The previous register follows byte-for-byte. No whole-branch build or CI pass is claimed.

---

# Current update: 2026-10-16 18:35 UTC

The [checked actual meeting-stalk weighted-length identity](Faltings/ORIGINAL_MEETING_STALK_WEIGHTED_LENGTH_CHECKED_2026-10-16.md) proves `(dimκ(v) B : ℕ∞) = original surface local intersection length * (dimκ(v) (W.residueField z) : ℕ∞)` for the actual horizontal–vertical meeting stalk `B`. Its base-field action comes from the actual finite-fibre structure map and germ. Existing actual stalk finiteness supplies finite-dimensionality. The literal surface quotient equivalence and a surjective-scalar submodule order isomorphism prove equality of the surface-module length and the stalk's self-length; no base-residue-field algebra is imposed on the original surface stalk.

This supersedes the preceding missing-action and surface/local-algebra length-transport entries for this exact meeting-stalk formula. The remaining comparison is between the actual meeting residue field and the original surface residue field, with their scalar actions. Finite-support/global-section decomposition is still required before summing local contributions; no identification of `Γ(W,O_W)` with one stalk or singleton-support assumption is introduced.

One checked producer and an exact five-report audit form this checkpoint. The initial residue-field alias instance failure was repaired by two explicit inherited Algebra annotations; its failure evidence remains retained. The preceding finite-support restriction-kernel Euler identity remains checked, while Cartier kernel identification, the global degree/Euler join, cycle/intersection and principal-divisor comparisons, global RR, intrinsic constant-field degrees, component higher vanishing, geometric adjunction and actual determinant/analytic metrics remain open. The earlier uncompiled compatibility facade is unchanged.

The previous register follows byte-for-byte. No whole-branch build or CI pass is claimed.

---

# Current update: 2026-10-16 18:17 UTC

The [checked finite-local-algebra formula](Faltings/FINITE_LOCAL_ALGEBRA_LENGTH_CHECKED_2026-10-16.md) proves `(dim_k B : ℕ∞) = length_B(B) * (dim_k (IsLocalRing.ResidueField B) : ℕ∞)` for a finite-dimensional commutative local `k`-algebra over any field. It is proved by finite-length induction, actual simple-factor/residue-field identification and exact-sequence additivity. One producer and its exact four-report audit passed on their first attempt; no project donor is added.

The algebraic length/residue-degree formula is now checked. The earlier local-comparison gap remains at the geometric joins: construct the actual compatible base-residue-field action on the finite meeting quotient/stalk, transport the original surface action and prove equality of surface-module and local-algebra lengths, match the actual residue fields and actions, and prove a support decomposition or justified singleton-support sections-to-stalk comparison. Neither a base-residue-field algebra structure on the original surface stalk nor `Γ(Z,O_Z)` equal to one stalk is assumed.

The previous finite-support restriction-kernel Euler identity remains checked. Its Cartier/inverse-ideal kernel identification, residue/cycle/intersection comparison, principal-divisor and global insertion/RR assembly still need completion. Intrinsic constants and their extension-degree factor, component higher vanishing, geometric adjunction, actual determinant/analytic metric constructions and full arithmetic RR remain open. The earlier uncompiled compatibility facade is unchanged.

The previous register follows byte-for-byte. Earlier broad length-formula gap prose is superseded only for the exact algebraic statement above; no completed geometric intersection comparison, whole-branch build or CI pass is claimed.

---

# Current update: 2026-10-16 18:04 UTC

The [checked actual finite-zero insertion Euler identity](Faltings/ORIGINAL_COMPONENT_FINITE_ZERO_EULER_CHECKED_2026-10-16.md) proves `χκ(v)(L) − χκ(v)(kernel of the actual restriction unit) = dimκ(v) Γ(Z,O_Z)` on the literal original component, for genuine locally rank-one `L` and a closed `Z` finite over the arithmetic base residue field. Both component H1 terms remain. Kernel H0/H1 finiteness is derived from the canonical exact row; no kernel-line assumption or component H1/H2 vanishing is used. Only the finite supported quotient has vanishing H1.

The right-hand side is independent coordinate-algebra dimension, obtained through actual quotient H0 transport. Two producers, two missing previously checked D donor owners, and an eight-report audit form this checkpoint. Existing SixTermEuler proof bytes are unchanged apart from two explicit imports.

The actual restriction-kernel Euler increment is now checked. Its identification with the intended Cartier/inverse-ideal tensor line, local residue-degree/length/cycle comparison, principal-divisor and global insertion/RR assembly remain open. Intrinsic constants and their extension-degree factor, geometric adjunction/intersection, higher component vanishing, actual determinant/analytic metrics and full arithmetic RR remain separate obligations. The blocked vanishing route and earlier uncompiled compatibility facade are unchanged.

The previous register follows byte-for-byte. Earlier broad Euler-gap prose is superseded only for this exact finite-support kernel identity; no full-RR, whole-branch build or CI claim is made.

---

# Current update: 2026-10-16 17:20 UTC

The [checked original-component cohomology finiteness theorem](Faltings/ORIGINAL_COMPONENT_BASE_RESIDUE_COHOMOLOGY_FINITE_CHECKED_2026-10-16.md) proves finite generation over the actual **arithmetic base residue field κ(v) in every degree** for genuine locally rank-one sheaves on the literal original vertical component. There is no finite-atlas or cohomology-finiteness premise. The existing any-line finite-presentation construction, projective cohomology finiteness and actual closed-immersion/native-scalar transport are now joined in one checked theorem.

This closes the individual-component H0/H1-finiteness gap over κ(v) for those inputs, superseding the earlier missing-status prose below. One producer and a three-report audit are checked; all existing dependency sources remain unchanged.

Keep κ(v), the component generic-point function field κ(x), and intrinsic global constants Γ(D,O_D) distinct. The function field is not assumed finite. The intrinsic constants' field/finite-extension/cohomology-action bridge and its extension-degree comparison remain open; no constant-field degree-one normalization is imposed. H1 is retained.

Higher vanishing, Euler, cycle-length/residue-degree, native insertion/exact rows, geometric RR/adjunction/intersection, actual determinant and analytic metric constructions, and final arithmetic RR remain open. The previous uncompiled compatibility facade is unchanged and remains uncompiled. The previous register follows byte-for-byte; no whole-branch build, CI pass or full-RR conclusion is claimed.

---

# Current update: 2026-10-16 17:10 UTC

The [checked full-fibre residue-cohomology finiteness adapter](Faltings/FULL_FIBRE_RESIDUE_COHOMOLOGY_FINITE_CHECKED_2026-10-16.md) proves finite generation over the actual residue field in **every cohomological degree** for a line sheaf on the full scheme-theoretic vertical fibre supplied with a finite affine line-bundle atlas. In particular, H0/H1 finiteness is now derived for those inputs, rather than assumed. Fibre separatedness is also derived from properness and base change; the finite affine atlas remains explicit input.

The proof joins the checked projective finite-presentation/finiteness endpoint and closed-immersion cohomology transport, then compares the native scalar actions through `residueScalar_compat`. One producer and a three-report audit are checked. The earlier full-fibre H0/H1-missing status below is superseded in this exact scope.

Higher vanishing (`q >= 2`) is still unproved here, and complete `FibreCohomologyFiniteness` assembly still needs `H2plus_vanish`. The existing actual individual-component geometry is retained; its separate cohomology/scalar attachment, finite H0/H1 and Euler endpoint remain open. Cycle-length/residue-degree, insertion/exact rows, geometric RR/adjunction/intersection, actual determinants and analytic metrics, and final arithmetic RR remain open. H1 and the intrinsic constants-field degree are preserved. The previous uncompiled compatibility facade stays uncompiled; no aggregate or facade is changed by this checkpoint.

The previous register follows byte-for-byte. Only the precisely scoped full-fibre finiteness gap above is closed; no higher-vanishing, whole-branch build, CI, or full-RR claim follows.

---

# Current update: 2026-10-16 16:59 UTC

The [checked Muse residue-scalar and formal-metric checkpoint](Faltings/MUSE_SCALARS_AND_METRIC_CHECKED_2026-10-16.md) adds nine checked producers and two audits with 40 reports. It also publishes one explicitly **UNCOMPILED COMPATIBILITY FACADE** atomically with the checked `DetLatticeCore` owner; the full facade and whole branch have not been compiled.

- Checked: the actual residue field, its action on full-vertical-fibre sections, the reduction map, and scalar compatibility from the pullback square. Finite H0/H1, higher vanishing, and complete finiteness assembly still need integration. The actual original-component construction already exists; this full-fibre result is not its missing cohomology/scalar adapter.
- Checked: conditional formal pairing/degree, metrized-bundle, Green-pairing multiplicativity, residue-normalization, and determinant-comparison identities. Green/metric/realization data remain inputs. Neither nontrivial divisor dependence nor actual determinant RΓ, degree splitting, analytic metric construction, or the complete Faltings theorem is constructed.
- Uncompiled compatibility only: `Mumford/IntegralLinesOmegaSq.lean` now imports the checked owner and omits its byte-identical old `DetLattice` block, preserving every remaining proof. Its missing prerequisite receipts and two official artifact families are recorded in the note. No full-facade acceptance is implied.

The full Muse vanishing route remains blocked by eight missing Mayer–Vietoris artifact families and existing quarantined archives; no extraction or integration is included. Proper-component H0/H1 and Euler, cycle-length/residue-degree, native insertion/exact-row, geometric RR/adjunction/intersection, actual determinants/metrics and analytic comparison, and final arithmetic RR remain open. H1 and the intrinsic constants-field degree remain explicit.

The previous register follows byte-for-byte. This update supersedes its statements that all residue-scalar and formal metric work is merely prepared or excluded, only within the checked scope above; all stronger mathematical and whole-branch claims remain unaccepted.

---

# Current update: 2026-10-16 16:44 UTC

The [checked Muse cohomology and conditional-defect integration](Faltings/MUSE_COHOMOLOGY_AND_DEFECT_CHECKED_2026-10-16.md) adds eight focused producer sources, three missing previously checked donor sources, and two audits covering 49 declarations. The existing `DerivedAdjunction` and 142 other combined-audit dependency sources remain byte-identical; aggregate facades are untouched.

- Checked: all-degree closed-immersion sheaf-cohomology transport and its actual full-vertical-fibre specialization, including O_K-linearity. The fibre's projective line-pushforward finite-presentation theorem retains separatedness and finite-affine-atlas hypotheses. The combined audit verifies coexistence with the existing normalization, projective finite-module endpoint and original-component owner; it does not supply a new component cohomology endpoint.
- Checked: uniform corrected loglog/defect consequences with the constant preceding all degeneration parameters. The first bound assumes `Theorem7Data`; the linear-domination bound additionally assumes `LogLogDominated`. Graph/analytic/metric inputs remain hypotheses, and the stronger uncorrected uniform bound is not claimed.

The actual original-component construction already exists. Its literal cohomology/scalar attachment and finite H0/H1, cycle-length/residue-degree, native insertion/exact-row, Euler, geometric curve RR/adjunction/intersection, determinant metrics and analytic metric comparison remain open. H1 and the intrinsic constants-field degree are retained. Later Muse residue-scalar work and separate metric preparations are not included. Full RR and whole-branch/CI acceptance are not claimed. The cohomology import failure and later pre-setup binding failure are preserved in the receipt's provenance; subsequent accepted executions are identified precisely.

The previous register follows byte-for-byte; this update supersedes only the specific transport and conditional-bound statuses described above.

---

# Current update: 2026-10-16 16:22 UTC

The [checked Muse component-normalization integration](Faltings/MUSE_COMPONENT_NORMALIZATION_CHECKED_2026-10-16.md) adds three focused producers and an eight-declaration axiom audit. The Arakelov component increment is correctly `(d+C,C) + logqv*(1-genus)`, and the bridge to `1/2*(C,2d+C-omega)` is proved from symmetric bilinearity and the supplied adjunction identity. A separate bridge hypothesis is no longer needed. All eight reports use only `propext`, `Classical.choice`, and `Quot.sound`.

This closes the corrected normalization-bridge integration only. Curve RR and adjunction remain hypotheses of the abstract component package, whose attachment to actual original-component Euler/intersection data is still open. The actual component construction and the checked Main all-degree projective finite-module endpoint already exist and are retained. Original-component cohomology/scalar attachment, proper-component finite H0/H1, cycle-length/residue-degree, native insertion/exact-row, Euler, geometric adjunction/intersection, metric/determinant and final RR remain open. H1 and the intrinsic constants-field degree are retained. Later Muse transport/residue-scalar work and aggregate facades are not accepted by this packet; no whole-branch or CI acceptance is claimed.

The previous register follows byte-for-byte, with historical status prose superseded only by this precisely scoped update.

---

# Current update: 2026-10-16 07:40 UTC

The [Main projective finite-cohomology milestone](Faltings/MAIN_PROJECTIVE_FINITE_COHOMOLOGY_CHECKED_2026-10-16.md) completes current validation of the frozen 27 producer cuts, including the all-degree projective finite-module endpoint. Twelve additional checked producer owners, four audits (111 reports) and four missing accepted donor sources form this packet. Earlier prose below saying the projective finite-module endpoint or remaining Main joins require validation is superseded by this update; the earlier record is retained unchanged for provenance.

The next gaps are the actual original-component closed-immersion/cohomology attachment and its literal residue-field scalar restriction/tower. Proper-component finite H0/H1 is not yet certified. Cycle-length/residue-degree, native insertion/exact-row, Euler, adjunction/intersection, metric/determinant and RR remain open. H1 and the intrinsic constants-field degree must be retained. Historical U entries and excluded insertion work are not upgraded by this milestone. No whole-branch or CI acceptance is claimed.

---

# Faltings: current mathematical and validation gaps

As of 2026-10-16 04:34 UTC. Branch: `codex/faltings-branch`.
Verified remote preimage for this focused update: [`5d51ed869278b2ad254aa1ea124de39bf89f4a7b`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/5d51ed869278b2ad254aa1ea124de39bf89f4a7b).

This is the authoritative current register; earlier “current”, “next” and publication-hold prose is superseded where it conflicts. The [complete previous register and iteration history](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/docs/FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md) remain preserved at that pinned revision. Checked/published work is separated from open mathematical construction, authored-but-unvalidated candidates and operational/publication work. Focused acceptance applies only to exact covered sources, not an entire branch or broad import facade. The component geometry, native ideal/stalk/local-frame chain, [native Cartier and local rank one](Faltings/ORIGINAL_VERTICAL_COMPONENT_NATIVE_CARTIER_CHECKED_2026-10-15.md), [native positive twist/cancellation](Faltings/ORIGINAL_VERTICAL_COMPONENT_NATIVE_POSITIVE_TWIST_CHECKED_2026-10-15.md), and [actual component projective line-pushforward FP](Faltings/ORIGINAL_VERTICAL_COMPONENT_PROJECTIVE_LINE_FP_CHECKED_2026-10-15.md) remain checked. The earlier independent section update constructs actual nonzero global sections for every component line L and for the structure module at every common sufficiently positive projective cocycle twist. It also checks the normalized tensor identification with the same cocycle line and derives integrality of the literal component. See the [exact section/tensor/integrality scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_POSITIVE_SECTIONS_CHECKED_2026-10-15.md). Twelve focused producers, four missing accepted donor cores and five audits covering thirty-four declarations are included. The existing affine-section invertibility producer is the explicit new acceptance exception to the historical source-only ledger. The [actual regular zero-scheme milestone](Faltings/ORIGINAL_VERTICAL_COMPONENT_REGULAR_ZERO_SCHEMES_CHECKED_2026-10-15.md) now constructs the literal zero immersion of a nonzero line section and proves regular kernel equations at every point. Five additional focused producers and four audits covering twenty-one declarations are checked. The [actual finite zero-scheme milestone](Faltings/ORIGINAL_VERTICAL_COMPONENT_FINITE_ZERO_SCHEMES_CHECKED_2026-10-15.md) now proves those same native zero schemes finite over the intrinsic residue field, through four additional producers and four audits covering ten declarations. The [native finite-zero degree/H0 milestone](Faltings/ORIGINAL_NATIVE_ZERO_DEGREE_H0_CHECKED_2026-10-15.md) now proves restricted-line section-dimension independence over the literal residue field and genuine derived H0 comparison on finite schemes. Five focused producers and two audits cover eleven declarations. The [normalized native inverse-ideal/tensor milestone](Faltings/ORIGINAL_NATIVE_IDEAL_TENSOR_CHECKED_2026-10-15.md) now identifies the actual zero ideal with the inverse original line and proves the literal tensor-inclusion square. Seven new producers and six audits cover forty-four declarations, with one previously accepted tensor-section donor update. Cycle-length/residue-degree identification, proper-component finite H0/H1 and Euler/RR attachment remain open; no constants-field degree-one normalization is imposed. Held native insertion/TwistTensorCore is excluded; later ledger bytes and unrelated U statuses are retained. No whole-branch or CI claim is made.

## Independent checked milestone — projective cohomology prerequisites (2026-10-15)

The [projective prerequisite packet](Faltings/PROJECTIVE_COHOMOLOGY_PREREQUISITES_CHECKED_2026-10-15.md) adds seven focused producers and three audits covering thirty-three declarations. It also supplies thirty previously accepted donor sources missing from this branch, with exact original source/terminal/artifact provenance. Existing identical dependency sources are not reuploaded.

- **R:** The genuine standard-cover Čech-to-derived comparison for quasicoherent modules on projective space is checked. A finite-cover cardinality argument gives actual cohomology vanishing above projective dimension, including dimension zero.
- **R:** Actual compatible coefficient sections produce maps from the canonical negative projective twist, with their exact chart-frame values. A finite supremum of the eventual bounds gives one common twist for a finite family.
- **R:** Sections of the actual canonical PNTwist are identified with homogeneous localizations using the original scalar action. Further geometric restrictions and frame independence preserve literal localization values. No broad P1 comparison facade is imported by the new cuts.

**Remaining boundary:** the historical projective finite-cohomology proof is genuine. The subsequent existing-Main prefix below now validates the Laurent comparison and constructed finite twist presentations through actual-kernel finite-presentation closure. The remaining twist-cohomology/finite-resolution joins and the arbitrary projective cohomology finite-module endpoint still require current validation. Actual finite H0/H1 on the proper component, the literal residue-field scalar attachment, cycle-length/residue-degree comparison, and the Euler/Picard/RR joins remain open. Component H1 and the intrinsic constants-field degree are retained. The held insertion/TwistTensorCore dependency remains excluded.

## Independent checked milestone — existing Main reuse prefix (2026-10-16)

The [exact Main-reuse checkpoint](Faltings/MAIN_REUSE_PREFIX_CHECKED_2026-10-16.md) restores and revalidates historical proofs through actual-kernel finite-presentation closure: 16 focused producers, 7 audits covering 184 declarations, and 4 previously accepted prerequisites missing from the parent branch. The 102-file source closure is exact; 75 identical parent sources are retained without reuploading.

- **R:** Genuine homogeneous-fraction/canonical-twist comparison; finite twist sums and exact section-span surjectivity; localization and PNCover Čech/derived comparison.
- **R:** Laurent contracting homotopy and localization embedding, actual Laurent Čech comparison, and the literal projective structure-map scalar action.
- **R:** Section/affine-open/twist-sum epimorphisms, constructed finite twist presentations, and Noetherian finite presentation of the actual kernel. The original proof bodies are preserved with accepted declaration-owner reuse. A missing direct `CoherentRestrictionCore` import was repaired and the unchanged seven-declaration kernel audit passed.

These are recovered and currently checked existing Main results, not new theorem claims. The actual projective cohomology finite-module endpoint, proper original-component finite H0/H1, native vertical insertion/exact-row, and Euler/determinant/RR joins remain open. PNTop/PNH0, separate donor-transfer work and later resolution candidates are not included; component H1 and constants-field degree remain intact. The held native insertion/TwistTensorCore work and later historical U statuses are unchanged.

## Checked and published; remove from the open queue

The actual horizontal/vertical local stalk, ideal, quotient, residue-field and length chain now feeds the exact finite sum. [OriginalHorizontalVerticalFiniteContribution.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/Faltings/Calculus/OriginalHorizontalVerticalFiniteContribution.lean) proves `originalHorizontalVertical_finiteContribution_actual` at the baseline. This closes the stated local finite-contribution task; it does not construct a regular surface's component, its self-intersection or the volume-exact arithmetic Euler-characteristic row.

The original height-one point now produces its actual reduced fibre component, literal closed immersion and kernel, original point closure, proper morphism to the intrinsic finite residue field and same-map base factorization. [Exact checked scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_GEOMETRY_2026-10-14.md): producer and audit8 passed. This closes the component-construction/immersion prerequisite of item 1, not regular-to-Cartier or RR.

The first local algebra prerequisite is also checked: [principal maximal ideal implies principal ideal ring](Faltings/LOCAL_PRINCIPAL_MAXIMAL_IDEAL_2026-10-14.md), including nonreduced quotients. The [quotient/Nakayama and two-generator prime-ideal local algebra](Faltings/LOCAL_TWO_GENERATOR_PRIME_2026-10-14.md) is now checked too. The [regular-local height-one principal/nonzerodivisor generator step](Faltings/REGULAR_LOCAL_HEIGHT_ONE_GENERATOR_2026-10-14.md) is now checked under explicit genuine regularity and dimension ≤ 2 hypotheses. The [actual component kernel and affine prime identification](Faltings/ORIGINAL_VERTICAL_COMPONENT_PRIME_IDEAL_2026-10-14.md) is also checked: the SAME immersion kernel is the closure vanishing ideal, and its affine ideal is the original primeIdealOf x. The [SAME native component stalk-map kernel is now checked prime of height one](Faltings/ORIGINAL_VERTICAL_COMPONENT_STALK_PRIME_2026-10-14.md), via actual affine localization and the original stalk-dimension-one index. The [explicit original regular integral model adapter](Faltings/ORIGINAL_REGULAR_MODEL_COMPONENT_GENERATOR_2026-10-14.md) now derives actual Noetherianity and produces nonzerodivisor generators of those SAME native stalk kernels under the original integrality, all-stalk regularity equality and local dimension ≤2 hypotheses. The [actual ideal-sheaf affine module comparison](Faltings/IMMERSION_IDEAL_AFFINE_MODULE_2026-10-14.md) now identifies sections with the native ring-map kernel, preserves its literal inclusion and derives finite presentation over the Noetherian affine coordinate ring. The [SAME actual ideal module and ideal-sheaf sections now genuinely localize to the native stalk kernel](Faltings/IMMERSION_IDEAL_STALK_LOCALIZATION_2026-10-14.md), preserving the original inclusion and surface germ. The [native original component stalk singleton basis/freeness and same-affine-ideal localization transport](Faltings/ORIGINAL_VERTICAL_COMPONENT_STALK_RANK_ONE_CHECKED_2026-10-15.md) are now focused-checked: the exact producer and three-declaration audit passed with only `propext`, `Classical.choice`, and `Quot.sound`. The [actual ideal-sheaf QC/affine finite-presentation donor and matched principal-localized basis spreading](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md) are now focused-checked too. The denominator avoids the actual point prime; the genuine basic open contains the point; the localized germ sends the resulting basis exactly to any specified native stalk basis. The [principal-Spec frame, exact over-surface localization square and genuine surface-basic-open frame of this same ideal sheaf](Faltings/ORIGINAL_VERTICAL_COMPONENT_ACTUAL_OPEN_FRAME_CHECKED_2026-10-15.md) are now focused-checked. The [frame-to-literal-kernel regular equations, off-support unit equations and all-point native ideal-sheaf local rank one](Faltings/ORIGINAL_VERTICAL_COMPONENT_NATIVE_CARTIER_CHECKED_2026-10-15.md) are now checked. The exact conclusion covers every original surface point and the same `immersionIdealSheaf i`. The [native positive twist and same-ideal tensor cancellation](Faltings/ORIGINAL_VERTICAL_COMPONENT_NATIVE_POSITIVE_TWIST_CHECKED_2026-10-15.md) are now checked. Item 1 still needs the canonical insertion adaptation with the literal tensor-inclusion identity and exact row; no legacy wrapper or RR acceptance follows automatically.

The [actual original-component projective embedding and arbitrary-line pushforward finite presentation](Faltings/ORIGINAL_VERTICAL_COMPONENT_PROJECTIVE_LINE_FP_CHECKED_2026-10-15.md) are now focused-checked independently of canonical insertion. Compactness is derived from the already checked proper morphism to the true residue field, then a finite affine trivializing atlas is constructed from local rank-one frames. This establishes the finite-presentation prerequisite of item 2. The independent [common positive-section milestone](Faltings/ORIGINAL_VERTICAL_COMPONENT_POSITIVE_SECTIONS_CHECKED_2026-10-15.md) now also constructs actual nonzero sections for L and the structure module at all sufficiently large common cocycle powers, with genuine tensor/line identification and actual component integrality. The subsequent [regular zero-scheme join](Faltings/ORIGINAL_VERTICAL_COMPONENT_REGULAR_ZERO_SCHEMES_CHECKED_2026-10-15.md) constructs the actual closed zero immersion and proves regular local equations, including on the literal positive component twists. Finiteness of those native zero schemes over the intrinsic residue field is now checked separately. Restricted-line degree independence and genuine finite-scheme H0 comparison are now checked separately. The actual inverse native ideal and section-normalized tensor-inclusion square are now checked. Proper-component finite H0/H1, cycle-length normalization and Euler/RR remain open.

## Corrected foundational Riemann–Roch reuse

- [P1SheafDuality.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/SheafCohomology/P1SheafDuality.lean) already supplies actual `ArithCoh.P1Geom.sheafH0_coeff` and `sheafH1_coeff` for O(n) on P1 over **any commutative ring**. In particular, over a finite field they give dim H0−dim H1=n+1 without assuming RR. This special case is available and should be reused after proving that the actual component/line is P1/O(n).
- General `CurveRRData.riemannRoch` in [M5GagaRR.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/Archimedean/M5GagaRR.lean) is conditional on the actual chiStep/chiFactor, degree representatives, base dimensions and duality data. A bounded reverse search of the authorized Main/DRR/Faltings/Mumford sources found no supplied actual constructor discharging these fields. The `vertical_slope` consumer assumes hRR. This is neither “all finite-field RR absent” nor “general actual curve RR complete.”
- Reuse the genuine projective finite-cohomology, Serre-vanishing and projective-space duality machinery: [ProjectiveCohomology.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/ProjectiveFiniteness/ProjectiveCohomology.lean), [SerreVanishing.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/ProjectiveFiniteness/SerreVanishing.lean), and [AllDegrees.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/PNSerreDuality/AllDegrees.lean). Those donors still require the original component/scalar/cohomology attachment.

## Current vertical RR critical path

1. **Actual regular-surface component and literal inclusion.** The original height-one point produces the genuine reduced component C_v and its literal closed immersion. Under the original explicit integrality, all-stalk regularity and local dimension ≤ 2 hypotheses, the same kernel ideal now has regular principal equations around every surface point, including the off-component unit case. The actual native module `immersionIdealSheaf i` is checked `LocallyRankOne`; its affine section/inclusion and localized-germ comparisons remain checked. The native positive twist `N(C_v)`, its local rank one and the cancellation `immersionIdealSheaf i ⊗ N(C_v) ≅ N` are now checked. The next work is the canonical insertion adaptation, with the literal tensor-inclusion normalization and ensuing exact row. Matching a prescribed stalk basis is not an extra prerequisite. Historical `i.ker.IsInvertible` and `i.ker.toModules` wrappers remain unvalidated and are not silently substituted for the native module. A nonempty vertical component is not finite-flat over O_K; the horizontal relative finite-flat Cartier record cannot replace it. Whole-fibre ideal data does not supply component decomposition/multiplicities.
2. **Actual component cohomology and degree.** The original component embedding into the surface's projective ambient space and finite presentation of the pushforward of every locally rank-one component sheaf are now checked; no finite-presentation or finite-atlas input is assumed for the component endpoint. Actual common positive sections, normalized cocycle-line tensor identification and component integrality are now checked. Their literal native zero schemes and regular local equations are now checked, with finite affine atlases derived from compactness. These same zero schemes are now proved finite over the intrinsic residue field. Restricted-line section dimensions now equal the actual zero-scheme coordinate-algebra dimension under the literal residue-field action; genuine finite-scheme H0 has the same dimension. The native zero ideal is now identified with the genuine inverse frame-cocycle line, and tensoring its literal inclusion gives the original section map under the constructed cancellation isomorphism. Cycle-length/residue-degree identification and proper-component H0/H1 still require their actual attachments. Use the original restriction quotient and closed-immersion cohomology comparison, and obtain the true finite-field action and finite H0/H1 of the restricted line. Evaluate its cohomological RR/degree identity, retaining the constants-field degree. Do not silently assume geometric connectedness or constants-field degree one. General component RR has not been supplied by the conditional consumer or by the P1 special case alone.
3. **Volume-exact arithmetic chi with both H0 and H1.** Prove the same-map equality Δchi=log(card H0(C_v,M))−log(card H1(C_v,M)), then its finite-field dimension form. Reuse the actual Ext/LES maps and [SheafLambdaExact.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/DRR/Divisor/SheafLambdaExact.lean) after establishing its finite-module and H2-vanishing or last-map-surjectivity hypotheses. Component H1 must not be set to zero. Infinite-place metric/volume compatibility of the actual vertical insertion is required; a Picard-class identity alone loses numerical torsion log-cardinality.
4. **Original component adjunction/global pairing.** Identify degree and chi(O_C) with the same global intersection pairing and dualizing line, preserving multiplicities and constants-field normalization. Derive the literal vertical increment <C,2D+C−omega>/2. Generic bilinear rearrangement or a numerical eulerCharRR definition does not construct this arithmetic chi.

DRR's finite-supported H1/native H0 row and Ext–LES extraction are now checked and published at e64c3c7b09d64df86584681ad333298fcea4b877. Reuse [the exact D scope](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/docs/DRR/ORIGINAL_SUPPORTED_H1_AND_H0_ROW_CHECKED_2026-10-14.md); its finite-support H1 vanishing must not be transferred to a general proper vertical component.

## Horizontal and other 1984 obligations retained

- Horizontal RR still needs the same-arithmeticInsertion Green norm comparison, actual infinite-place increment, principal-relation/generation independence and the cohomological chi/pairing attachment.
- The original universal two-point divisor has authored quotient/gluing/inclusion and rank-two finite-flat candidates; retain their validation needs, actual ordered factor-swap and Sym² descent, determinant H0/H1 filtration/signs, genuine Green O(p)/canonical area, theta and presentation independence. Do not reopen a source-built predecessor as wholly absent or call an uncompiled source accepted.
- Theorem 2: actual large-degree Haar volume/theta-Green estimates. Theorem 4: true component intersection matrix/radical and Jacobian/theta/Néron–Tate/Mordell–Weil/signature attachments. Theorem 5: dualizing positivity and effective-section/adjunction estimates.
- Theorem 6: one canonical Mumford section, its own finite orders, intrinsic duality/trace, integral descent and Quillen/delta metric normalization; reuse Mumford ownership. Theorem 7: actual elliptic Weierstrass/discriminant/period-eta/Green normalization. Theorems 8–9: genuine effective-divisor/section correspondence, Green L² lattice and classwise pole, covering/projection geometry, bad-image/reducible-divisor and Gaussian estimates.
- Theorem 3 RR does not require proving Noether first; its base constant is chi(O_X).

## Separate 2021 degeneration obligations retained

Construct the genuine semistable analytic/plumbing family and its period/residue/parameter-to-graph-length comparison; prove uniform original Green asymptotics including collisions/diagonal and separating/nonseparating cases; connect actual Quillen/determinant/delta and det Im Ω with exact constants; establish general dual-graph aggregation and model independence. Finite graph identities do not imply these analytic results. Retain the tracked source-sign normalization issue and the one-loop −6 log det(Im Ω) term.

## Validation and operational boundary

The exact local finite-contribution packet is checked/published, with no omitted completed packet found in the reconciled publication inventory. Historical universal-double and global/metric source candidates still need their own validation or construction. The actual height-one component geometry, all-point native regular kernel equations and local rank one of the genuine immersion ideal sheaf are now focused-checked. The native positive twist and same-ideal cancellation are also now checked. The next work is canonical insertion and its literal tensor-inclusion normalization, followed by the actual exact row. No whole-branch build or end-to-end 1984/2021 completion is claimed.



## Post-baseline source-only continuation — 2026-10-14, after 8c417d79

New bounded original-component reverse work is logged at
[ORIGINAL_VERTICAL_COMPONENT_CARTIER_REVERSE_CONTINUATION_2026-10-14.md](Faltings/ORIGINAL_VERTICAL_COMPONENT_CARTIER_REVERSE_CONTINUATION_2026-10-14.md).
The three modules were initially published **uncompiled**. All three exact producers are now focused-checked, with the audit scopes distinguished below:

- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentStalkRankOne.lean`: actual native immersion kernel singleton basis/freeness and corresponding **same-affine-kernel localized** basis, reusing the checked regular local generator and Mathlib's `Ideal.basisSpanSingleton`. Only `open Module` was added; see the [exact checked receipt and scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_STALK_RANK_ONE_CHECKED_2026-10-15.md).
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentIdealSheafDonor.lean`: the original immersion ideal sheaf's quasicoherence from the accepted closed-immersion QC core, and affine finite presentation from the accepted original projective Noetherianity and ideal-module sections theorem. Its exact producer and two-declaration audit passed; see the [bounded checked receipt](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md).
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentAwayUnitIdeal.lean`: the literal original component kernel is the unit ideal on an affine open outside its support, and each off-support surface point has such a neighborhood. Its exact producer passed; both declarations are covered by the eleven-declaration native-equation Gate audit. Execution of its older module-specific audit is not claimed.

Each source has an ordinary axiom-audit file. The rank-one and ideal-donor audits passed previously; the exact `OriginalVerticalComponentAwayUnitIdeal.lean` producer now also passes and is covered by the new native-equation Gate audit. The earlier basis-spreading and actual-open frame results remain checked. Literal native principal/regular equations, off-support unit equations and all-point native ideal-sheaf local rank one are now accepted in the [new bounded native packet](Faltings/ORIGINAL_VERTICAL_COMPONENT_NATIVE_CARTIER_CHECKED_2026-10-15.md). The native positive twist and same-ideal tensor cancellation are now checked separately. The next acceptance leaf is the canonical insertion adaptation with the original tensor-inclusion identity. The legacy ideal-module wrappers and later exact-row/RR candidates remain U.

Vertical component H0/H1, finite-field RR, exact arithmetic chi, adjunction/intersection and all terminal RR rules remain open. The other reverse 4→3→2→1 parent gaps are unchanged. No local Lean/Lake/kernel execution or CI acceptance was performed in that original source-only continuation. The later focused rank-one, ideal-donor, basis-spreading, actual-open frame, native regular-equation/local-rank-one and native positive-twist/cancellation acceptances are the explicit exceptions recorded here; none is a CI or whole-branch result.


## New reverse gap-5 iteration — principal localization and actual sheaf frames, 2026-10-14

This section supersedes the earlier *first missing leaf* description
"spread the native rank-one stalk basis to a principal localization."
That step was **authored and pushed** in the original continuation and is now **focused-checked**, including the matched-basis equality. See
[the original source ledger](Faltings/ORIGINAL_VERTICAL_COMPONENT_PRINCIPAL_SPREAD_2026-10-14.md) and the [exact 2026-10-15 acceptance](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md).

- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentBasisSpreading.lean` obtains the
  original immersion-ideal-module's basis over `Localization (.powers r)`
  using Mathlib's `Module.FinitePresentation.exists_basis_localizedModule_powers`,
  with `r` outside the *actual* affine point prime and the actual surface
  basic open containing the point. For any specified native stalk basis `b`,
  the produced basis `b'` satisfies `LocalizedModule.lift ... (b' j) = b j`
  for every index under the existing genuine ideal-section-to-stalk-kernel map.
  The exact producer and all three audit declarations passed; no new
  finite-presentation or localization theorem is rebuilt.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentPrincipalSpecLineFrame.lean`
  uses the accepted canonical `idealAffineTildeIso`, `principalTildeBasisFrame`
  and `freeOneIso` cores to trivialize the true original immersion ideal
  sheaf over the principal localization Spec, retaining an explicit basis
  parameter. Its producer and the seven-declaration Gate audit passed.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentPrincipalBasicOpenIso.lean`
  uses Mathlib's affine basic-open localization to identify the principal
  Spec with the actual original surface basic open as schemes. Its exact
  producer passed and its two declarations are covered by the ten-declaration
  actual-open Gate audit. The additional over-surface morphism equality
  is checked in `OriginalVerticalComponentPrincipalOpenSquare` below.
- **U:** `OriginalVerticalComponentAwayLineFrame.lean` completes the
  off-component unit-equation case in the existing `IsInvertible`
  local equation format, then constructs an actual restricted ideal
  sheaf frame using Vasiu/RelativeCanonical.

**The on-support module-sheaf frame and over-surface square remain checked.**
The new native packet additionally derives literal kernel principal/regular
equations from that frame, checks the off-support unit equations and native
sheaf frames, and proves local rank one of `immersionIdealSheaf i` at every
surface point. A prescribed-stalk-basis matching condition is unnecessary for
this route; the earlier matched-basis theorem remains checked.
The native positive twist and same-ideal tensor cancellation are now checked.
**The next missing gap-5 leaf** is canonical insertion and its literal
tensor-inclusion normalization, followed by the actual exact row. The old off-component
`AwayLineFrame` and global `IsInvertible`/`toModules` wrappers retain U status;
the checked native modules supply the stated geometric conclusions directly.
Vertical cohomology, H0/H1, finite-field RR, arithmetic chi, adjunction and the
original horizontal/infinite/divisor rules remain open. Parent gaps 4, 3, 2, 1
and terminal 1984/2021 assertions are unchanged.

**Validation:** the original four module-specific `#print axioms` files
were committed without execution. Basis spreading subsequently passed its
three-declaration audit. The principal-Spec and basic-open producers now
also pass, covered by the new seven- and ten-declaration Gate audits in the
[exact frame-chain receipt](Faltings/ORIGINAL_VERTICAL_COMPONENT_ACTUAL_OPEN_FRAME_CHECKED_2026-10-15.md).
All seventeen Gate reports list only `propext`, `Classical.choice` and
`Quot.sound`. The off-component line-frame source remains U, and its audit
remains unexecuted. Execution of the older principal-Spec/basic-open
module-specific audit files is not claimed. No whole-branch or CI claim is made.


## Reverse gap-5 continuation — genuine native vertical Cartier source / DRR positive-twist reuse (2026-10-14)

See [the exact new proof chain and status ledger](Faltings/ORIGINAL_VERTICAL_COMPONENT_GLOBAL_CARTIER_REVERSE_2026-10-14.md).
The original continuation supplied source-level frame, equation and legacy global-wrapper candidates. The exact frame chain and the native equation/nonzero producers are now checked. New native modules prove all-point regular equations and local rank one directly. The positive-twist wrapper has now been adapted to this actual native ideal sheaf and checked; the legacy global wrapper and later insertion candidates retain U status:

- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentPrincipalOpenSquare` identifies the actual localization-to-surface map with the original basic-open immersion using their same image and the exact canonical triangle over the original surface. Its generic original-module-sheaf pullback square is checked; the producer and covered Gate audit declarations passed. The added open-immersion instance is derived by unfolding the existing composite.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentActualOpenLineFrame` descends the actual `immersionIdealSheaf i` frame to a genuine original surface principal open using that exact square. At every component point, under the original explicit regular-integral-model hypotheses and affine neighborhood input, it produces a containing open with a unit-module-sheaf frame. Its producer and the ten-declaration Gate audit passed; no native ideal equation or global Cartier conclusion is included.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentNativeIdealEquation` and `OriginalVerticalComponentLineFrameEquation` derive a singleton basis and a principal equation for the literal original ring-map kernel from the actual ideal-sheaf frame. On a domain, nonzero ideal implies the constructed generator is regular. The generic scheme-theoretic equation lemmas explicitly require `QuasiCompact i`; the component caller derives it from closed immersion, without adding an original-model hypothesis. The existing section/inclusion comparison is retained. Both producers and five covered Gate audit declarations passed.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentNonzeroAffineIdeal` derives nonzero literal original affine ideal at each incident component point from the original height-one prime on the integral surface. Its source bytes are unchanged; its producer and covered Gate audit declaration passed.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentAwayCartierEquation` obtains the explicit regular unit equation on a genuine affine basic-open neighborhood of each off-support point, using the checked native unit-ideal result. It does not invoke the legacy off-support ideal-module frame.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentNativeCartier` combines the support and complement cases to prove `originalRegularModel_componentIdeal_regularLocalEquations`: every original surface point has a basic-open neighborhood on which the literal `i.ker.ideal` is generated by a nonzerodivisor. The exact native predicate is written out; the legacy `IsInvertible` wrapper is not used.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentNativeLocalRankOne` constructs actual ideal-sheaf unit frames off support and combines both cases to prove `LocallyRankOne (immersionIdealSheaf (originalVerticalComponentImmersion C x v hx))`. Its producer and two-declaration audit passed. This is the native sheaf, without an accepted `toModules` identification.
- **U:** `OriginalVerticalComponentGlobalCartier` combines these on-support nonzerodivisor equations with the existing off-support unit equations to produce the literal `originalRegularModel_componentIdeal_isInvertible` with target `i.ker.IsInvertible`, and obtains `LocallyRankOne i.ker.toModules` via existing Vasiu/Archimedean donors.
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentPositiveTwist` constructs common frames for `N` and the actual `immersionIdealSheaf i`, constructs `N(C_v)`, proves its local rank one and supplies the exact same-ideal cancellation `immersionIdealSheaf i ⊗ N(C_v) ≅ N`. It uses the proved native ideal-sheaf local rank one and the exact generic nine-declaration `PositiveTwistCommonFramesCore`; no horizontal finite-flat Cartier record or legacy `toModules` wrapper is used. Both producers and all thirteen Gate audit declarations passed. Canonical insertion and exact-row acceptance do not follow from this cancellation alone.

**Current acceptance frontier:** native all-point regular equations for the literal component kernel and local rank one of the actual `immersionIdealSheaf i` are checked, including off-support coverage. The native positive twist and same-ideal cancellation are now checked. The next step is canonical insertion with the literal tensor-inclusion identity and actual exact row. The accepted affine section/inclusion and localized-germ inclusion comparisons remain available. The genuine quotient/LES/determinant norm comparison still needs its own acceptance, retaining component H¹. Historical `i.ker.IsInvertible`/`i.ker.toModules` wrappers remain U. Generic cocycle/tensor cancellation does not establish the vertical arithmetic Euler-characteristic increment.

**Verification restriction:** execution of the original seven module-specific audit files is still not claimed. The earlier frame Gate audits remain checked; the new eleven-declaration native-equation Gate audit and two-declaration native-local-rank-one audit also passed, reporting only `propext`, `Classical.choice` and `Quot.sound`. Seven exact native producers are covered, including the byte-unchanged nonzero-ideal source. The adapted native positive-twist producer and its generic core now also pass their thirteen-declaration Gate audit with the same three axioms. The legacy global wrapper and all later insertion/cohomology/RR sources retain U status; the older module-specific positive-twist audit is not claimed executed. Other parent gaps and terminal 1984/2021 theorems are untouched; no whole-branch or CI receipt is claimed.


## Independent checked prerequisite — actual component projective line pushforward FP (2026-10-15)

The existing projective-finiteness infrastructure is recovered through seven exact narrow cores, rather than treated as mathematically absent. Eight producers and two Gate audits now check the following bounded chain:

- **R:** `FiniteAffineCoverCore`, `LineBundleCoherenceCore`, `FiniteLineBundleAtlasCore` and `AffineLineBundleCore` retain the actual finite affine cover/line-atlas structures, derive line coherence from local frames, construct a finite trivializing atlas under compactness, and establish actual affine section finiteness/finite presentation under the stated Noetherian assumptions.
- **R:** `LineChartModulesCore`, `LinePushforwardFinitePresentationCore` and `ProjectiveLinePushforwardCore` identify actual closed-immersion chart modules and transport their finite presentations to the genuine pushforward sheaf on the original projective-space implementation. The generic target universe is explicit; derived sheafification instances add no assumptions.
- **R:** `OriginalVerticalComponentProjectiveLineFP` constructs the literal embedding `i ≫ C.embedding`, proves it closed and over the actual arithmetic-base morphism, derives compactness/separatedness, and proves `SheafOfModules.IsFinitePresentation.{0}` for the pushforward of every `LocallyRankOne` component sheaf. The finite atlas and finite presentation are proved, with no extra global-generation, cohomology or RR hypothesis.

The generic Gate audit covers twenty-four declarations and the component Gate audit covers six, all with only `propext`, `Classical.choice` and `Quot.sound`. See the [checked note](Faltings/ORIGINAL_VERTICAL_COMPONENT_PROJECTIVE_LINE_FP_CHECKED_2026-10-15.md), [source-bound success receipt](Faltings/verification/ORIGINAL_COMPONENT_LINE_FP_RECEIPT_2026-10-15.json) and [successful log evidence](Faltings/verification/ORIGINAL_COMPONENT_LINE_FP_SUCCESS_LOGS_2026-10-15.txt). The latter contains exact producer success excerpts with full-log hashes, and both complete audit logs.

The entire 38-source closure excludes the held insertion dependency. Native canonical insertion/exact-row publication remains outside this packet. All existing U entries and later source-only ledgers remain unchanged. In particular, this focused recovery does not accept the broader historical arbitrary-line cohomology source merely because its FP prefix is now checked. The subsequent independent section milestone below now supplies nonzero sections at common sufficiently positive twists. Actual finite H⁰/H¹, Cartier zero-scheme construction/finiteness, finite-field RR, determinant/volume normalization and arithmetic RR remain open, with component H¹ retained.


## Independent checked milestone — actual common positive sections, tensor line and integrality (2026-10-15)

- **R:** `OriginalFiniteFieldActualAffineLineSections` proves invertibility of the actual affine global section module of a locally rank-one sheaf. `OriginalFiniteFieldAffineNonzeroLineSection` derives a genuine nonzero section on a nonempty affine separated scheme. The original frame/section map is retained; no chosen section, global basis or finite-field point avoidance is assumed. This exact existing affine-section producer is now the checked exception to the historical seven-source zero-cycle block below; the other six sources are not accepted by this packet.
- **R:** `FiniteDenominatorGluingCore`, `CoordinateBasicOpenCore` and `ProjectiveDenominatorsCore` extend an actual affine anchor to compatible coefficients at every sufficiently positive power. `TwistedModuleCore`, `PreimageChartCocycleCore` and `PreimageTwistedSectionsCore` glue them on the literal inverse-image cover and preserve the specified nonzero anchor through the original pushforward/restriction maps.
- **R:** `NonzeroPreimageTwistedSectionsCore` and `OriginalVerticalComponentPositiveSections` produce actual nonzero global sections of the explicitly defined projective cocycle-twisted module. For every locally rank-one component L, a single threshold works for both L and the actual structure module at every larger natural power. The threshold is the maximum of the two constructed thresholds; the target pushforward QC is derived from the previously checked FP result.
- **R:** `ModuleChartTensorCore` identifies the glued twisted module with the genuine sheaf tensor of the same scalar cocycle line and the original module, using literal sectionwise multiplication. It proves local rank one and identifies the unit-module twist with that scalar line. This is separate from the held vertical-component insertion normalization.
- **R:** `OriginalVerticalComponentIntegral` derives irreducibility from the actual immersion range and integrality from the already proved reducedness, without assuming the conclusion or geometric integrality over a chosen constants field.

The five included audits cover 2 + 12 + 10 + 2 + 8 declarations, all with only `propext`, `Classical.choice` and `Quot.sound`. The [checked note](Faltings/ORIGINAL_VERTICAL_COMPONENT_POSITIVE_SECTIONS_CHECKED_2026-10-15.md), [source-bound successful receipt](Faltings/verification/ORIGINAL_COMPONENT_POSITIVE_SECTIONS_RECEIPT_2026-10-15.json) and [exact successful log evidence](Faltings/verification/ORIGINAL_COMPONENT_POSITIVE_SECTIONS_SUCCESS_LOGS_2026-10-15.txt) record the selected stages. Unneeded finite-generator sources and their broader audit are omitted. No failed-stage material, compiled artifact or held insertion dependency is published.

**Next independent section-to-divisor step:** the following checked milestone now constructs the actual native zero schemes and regular kernel equations. Their finiteness over the intrinsic residue field is now checked in the following finite-zero milestone; identify the relevant cycle-length degree next. Nonzero does not mean nowhere zero. Component H¹ and the constants-field degree remain present; no finite-field point avoidance, general curve RR, arithmetic chi increment or metrized determinant comparison follows from this section construction. The historical ledgers below remain byte-identical and are superseded only for the exact affine-section producer acceptance identified above.


## Independent checked milestone — actual regular zero schemes of positive sections (2026-10-15)

- **R:** `IntegralLineSectionRegularCore` proves that an actual global line section on an integral scheme which vanishes on a nonempty open vanishes globally. Therefore the literal coordinate of a nonzero section is a nonzerodivisor on each nonempty frame open. The required generic `LocallyRankOne L` premise is explicit; it is not inferred from a missing binder. Unit coordinates are allowed.
- **R:** `SectionCoordinateIdealsCore` proves frame independence and exact restriction compatibility of the principal ideal generated by that original section coordinate. It reuses the already checked actual transition equation, with no chosen overlap identification.
- **R:** `FiniteFrameSectionIdealCore` constructs native ideal data using actual open-immersion pushforwards and a finite intersection, proves its ideal on each atlas chart is exactly the coordinate ideal, and constructs Mathlib's actual closed subscheme and immersion with that literal kernel.
- **R:** `RegularSectionZeroSchemeCore` derives regular local kernel equations at every point of this same zero immersion. Compactness and genuine local frames supply the finite affine atlas. `OriginalVerticalComponentSectionZeroSchemes` specializes the construction to the original component: integrality, separatedness, compactness and positive-twist local rank one are derived from accepted geometry and the exact tensor comparison. Every sufficiently positive literal twist of an actual component line therefore has a nonzero section and its constructed native regular zero immersion. This applies to L and the structure module at the common thresholds already checked; no finiteness or degree conclusion is inferred from the threshold alone.

Four exact audits cover 3 + 3 + 10 + 5 declarations, all with standard axioms only. See the [checked scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_REGULAR_ZERO_SCHEMES_CHECKED_2026-10-15.md), [source-bound successful receipt](Faltings/verification/ORIGINAL_COMPONENT_REGULAR_ZERO_SCHEMES_RECEIPT_2026-10-15.json), and [complete audit outputs plus labeled producer excerpts](Faltings/verification/ORIGINAL_COMPONENT_REGULAR_ZERO_SCHEMES_SUCCESS_LOGS_2026-10-15.txt).

**Remaining component RR boundary:** the following checked milestone proves the constructed zero schemes finite over the true residue field. Identify their cycle lengths with the relevant degree; attach actual finite H0/H1 and the exact Euler-characteristic insertion. Retain component H1 and the constants-field degree, with target chi(L) = deg(L) + chi(O). The held vertical-component insertion/TwistTensorCore publication is unchanged. Historical source-only ledgers below are preserved and do not gain acceptance from these new narrow sources.

## Independent checked milestone — finite native zero schemes on the original component (2026-10-15)

- **R:** `OriginalVerticalComponentDimension` derives topological dimension at most one from the actual closed immersion into the original one-dimensional fibre. It derives local Noetherianity from the same proper morphism to the intrinsic residue-field spectrum. Neither is a new component hypothesis.
- **R:** `AffineRegularQuotientLengthCore` applies the existing official finite-length theorem to each literal affine coordinate ring and regular coordinate. Its actual principal quotient is Artinian, including the unit/zero-ring case.
- **R:** `RegularIdealSubschemeFiniteCore` uses Mathlib's exact `subschemeObjIso` to identify native zero-scheme affine sections with these coordinate quotients. Their actual inverse-image opens cover the zero scheme. It proves local Artinianity, obtains compactness from the closed immersion, and derives a finite discrete and hence affine source. The same proper composite to an affine base is therefore finite.
- **R:** `OriginalVerticalComponentFiniteZeroSchemes` applies that chain to the actual native zero immersion of any nonzero component line section, retaining all-point regular kernel equations and deriving the finite affine atlas. Every sufficiently positive literal projective cocycle twist has such a nonzero section and native zero scheme finite over the original residue field. The existing common-threshold nonzero-section theorem for L and O can be combined with the arbitrary-section result for each; no constants-field identification is added.

Four producers and four exact audits cover 2 + 3 + 3 + 2 declarations, with standard axioms only. See the [checked scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_FINITE_ZERO_SCHEMES_CHECKED_2026-10-15.md), [source-bound successful receipt](Faltings/verification/ORIGINAL_COMPONENT_FINITE_ZERO_SCHEMES_RECEIPT_2026-10-15.json), and [audit outputs and labeled producer excerpts](Faltings/verification/ORIGINAL_COMPONENT_FINITE_ZERO_SCHEMES_SUCCESS_LOGS_2026-10-15.txt). The missing official quotient-theorem artifacts were restored from exactly two authenticated retained LTARs, without a compiler, network call or broad cache refresh; all prior accepted mappings were preserved.

**Remaining boundary:** cycle lengths and residue degrees, the intrinsic constants-field factor, actual finite component H0/H1, and the Euler/Picard comparison still need their own attachment. Component H1 is retained. No finite-field component RR, arithmetic RR, adjunction or metric/volume conclusion follows from finiteness alone. The held insertion/TwistTensorCore publication remains unchanged; the historical source-only ledgers below are preserved.

## Independent checked milestone — native finite-zero degree and genuine H0 (2026-10-15)

- **R:** `OriginalFiniteFieldSemilocalLineDegree` reuses the existing semilocal Picard-group theorem. A genuine invertible module over the actual finite coordinate algebra is linearly equivalent to that algebra over the same finite base field. Its four original declaration bodies are unchanged.
- **R:** `FiniteSchemeLineSectionsDegreeCore` derives coordinate-algebra finiteness from the literal finite structure morphism and derives invertibility of actual line sections from the accepted affine-frame theorem. Its section equivalence and finrank equality use explicit `rho.toAlgebra` and `Module.compHom` actions.
- **R:** `OriginalVerticalComponentNativeZeroDegree` constructs the same finite native zero scheme of a nonzero original component line section. Every genuine component line restricted to it has the dimension of its actual coordinate algebra over the original residue field. The finite atlas and finite morphism are derived; no constants-field normalization is added.
- **R:** `OriginalFiniteFieldDerivedH0Sections` preserves the original base-ring-linear HR degree-zero statement and uses the accepted `H0Sec_smul` comparison. `FiniteSchemeH0DegreeCore` composes it with the actual finite-scheme section equivalence. This is genuine derived H0 with the same scalar map, not a replacement vector space.

Five exact producers and two audits cover eleven declarations (eight degree declarations plus three H0 declarations), with standard axioms only. See the [checked scope](Faltings/ORIGINAL_NATIVE_ZERO_DEGREE_H0_CHECKED_2026-10-15.md), [source-bound receipt](Faltings/verification/ORIGINAL_NATIVE_ZERO_DEGREE_H0_RECEIPT_2026-10-15.json), and [audit outputs and labeled successful producer excerpts](Faltings/verification/ORIGINAL_NATIVE_ZERO_DEGREE_H0_SUCCESS_LOGS_2026-10-15.txt). The historical source-only entries for the exact semilocal and derived-H0 owners below are superseded only to this focused extent; unrelated U entries and later ledger bytes are preserved.

**Remaining boundary:** the normalized inverse native ideal and literal tensor-inclusion formula are now checked in the subsequent milestone. Attach coordinate-algebra dimension to cycle lengths and residue degrees with the intrinsic constants-field factor. Recover finite H0/H1 on the actual proper component and prove the exact Euler/Picard comparison. Component H1 is retained. Neither finite-field component RR nor arithmetic RR follows from these finite-scheme results. The held insertion/TwistTensorCore publication remains unchanged.

## Independent checked milestone — normalized native inverse ideal and tensor inclusion (2026-10-15)

- **R:** `InverseLineSectionMapCore` uses the actual inverse frame cocycle and the original section coordinate. `InverseLineNativeIdealMapCore` factors that same map through the literal kernel ideal sheaf of the native zero immersion, preserving its inclusion equation.
- **R:** `AffineLocalIsomorphismCore` and `InverseLineNativeIdealIsoCore` prove that factor is an isomorphism. On every nonempty affine chart subopen, the native kernel is the principal ideal generated by the original coordinate; integrality and the nonzero section allow cancellation. Surjectivity comes from actual principal-ideal membership. Local sheaf isomorphism criteria give the global isomorphism.
- **R:** `TensorFrameSectionCore` preserves the genuine sheafification unit, frame coordinates and right-unit map. `NativeZeroIdealTensorCore` proves the native ideal locally rank one and constructs L tensor I isomorphic to O with the exact inclusion square. The accepted `SheafTensorSectionCore` adjunction-extensionality theorem supplies equality of sheaf maps without assuming global section-tensor surjectivity.
- **R:** `OriginalVerticalComponentNativeIdealTensor` joins these maps with the existing finite regular native zero scheme on the literal original component. Its finite atlas, integrality and separatedness are derived. The map to the original residue field is unchanged, and unit equations/empty zero schemes remain allowed.

Seven new producers, one accepted donor update and six audits cover forty-four declarations. See the [checked scope](Faltings/ORIGINAL_NATIVE_IDEAL_TENSOR_CHECKED_2026-10-15.md), [source-bound receipt](Faltings/verification/ORIGINAL_NATIVE_IDEAL_TENSOR_RECEIPT_2026-10-15.json), and [exact audit outputs and labeled successful producer excerpts](Faltings/verification/ORIGINAL_NATIVE_IDEAL_TENSOR_SUCCESS_LOGS_2026-10-15.txt). The rank-one theorem explicitly retains its intended line and nonzero-section premises. Failed elaboration attempts and lock-contention evidence remain local and are not published as successes.

**Remaining boundary:** coordinate-algebra dimension versus cycle lengths and residue degrees, with the intrinsic constants-field factor; actual finite H0/H1 on the proper component; and the exact Euler/Picard comparison. The historical projective finite-cohomology foundation is genuine, while reconciliation of the currently consumed source/artifact closure is still operational work. Component H1 is retained. Neither finite-field component RR nor arithmetic RR is claimed. The held insertion/TwistTensorCore publication remains unchanged and is absent from this packet's source closure.

## Next reverse gap-5 iteration — original canonical vertical exact insertion (2026-10-14)

New focused source ledger: [ORIGINAL_VERTICAL_CANONICAL_INSERTION_EXACT_2026-10-14.md](Faltings/ORIGINAL_VERTICAL_CANONICAL_INSERTION_EXACT_2026-10-14.md).
This supersedes the preceding "missing canonical positive insertion map" entry **at source-candidate granularity only**:

- **U:** `OriginalVerticalComponentCanonicalInsertion.lean` constructs the ACTUAL arrow
  `N → N(C_v)` using the inverse `I.toModules ⊗ N(C_v) ≅ N` and the original
  `I.toModulesι : I.toModules → O_X`, with a pure section-tensor normalization.
- **U:** `OriginalVerticalComponentNativeSubscheme.lean` identifies the literal
  `C_v` with the subscheme of its SAME immersion ideal over `X`;
  `I.toModules` and `immersionIdealSheaf I.subschemeι` (and their ideal inclusions)
  are definitionally the same sheaf kernels. No new comparison assumption.
- **U:** `OriginalVerticalComponentNativeInsertionExact.lean` reuses DRR's
  actual `twistDownIdealTensorIso`, `insertionSequence`, `closedImmersion_unit_epi`,
  and `insertionSupportedQuotientIso` for this **vertical** native subscheme.
- **U:** `OriginalVerticalComponentOriginalExactRow.lean` transports the native
  source to the ORIGINAL `N` and constructs the candidate short exact row
  `0 → N → N(C_v) → j_*j^*N(C_v) → 0`, with genuine cokernel and quotient
  projection compatibility, *without assuming component H¹=0*.
- **U:** `OriginalVerticalComponentTensorNormalization.lean` and
  `OriginalVerticalComponentInsertionIdentified.lean` compare the kernel
  arrow with the independently defined ideal-tensor arrow via the
  **existing DRR pure tensor multiplication normalization**, and target exact
  identity of that same arrow in the original short exact row.
- **Validation:** these are UNCOMPILED Lean sources, with six narrow axiom
  audit source files which were **not executed**. No accepted R completion,
  CI check or verified end-to-end arithmetic RR result is claimed.

**Next genuinely missing geometric/cohomological join:** transport the
supported `j_*j^* M` to the original component `i_*i^* M` through the
over-surface scheme iso with the same restriction unit, establish its
literal base scalar/cohomology action, finite `H^0,H^1` and the long exact
determinant/volume increment *including nonzero component H¹*. Then
apply the genuine finite-field curve RR, component adjunction and global
pairing to get `hVertical`. The horizontal, infinite, decomposition,
Noether, zeta and 2021 degeneration endpoints remain open; parent gap
families 4→3→2→1 were not changed.


## Next reverse gap-5 iteration — literal original component H⁰/H¹ and determinant Picard class (2026-10-14)

See [the scoped exact proof/verification ledger](Faltings/ORIGINAL_VERTICAL_COMPONENT_H01_DETERMINANT_REVERSE_2026-10-14.md).
The previous top missing leaf was the supported quotient's **actual** original
component H⁰/H¹ and determinant class, not a second Cartier ideal. This round
adds EIGHT new **U/uncompiled** Lean modules plus eight **unexecuted** axiom
probe files:

- **U:** `OriginalVerticalComponentSupportedCohomology`: existing
  `ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv` applied
  ALL-DEGREE to the literal original immersion
  `i : C_v → C.X`, in particular both H⁰ and H¹. Retains the
  exact original base action through its **finite** scheme residue field.
- **U:** `OriginalVerticalComponentH2Vanishing`: H^q(C_v,L)=0
  for **q≥2 only**, derived from the actual original projective fibre
  two-affine cover, closed pushforward quasicoherence and all-degree
  closed-immersion cohomology transport. H¹ is NOT assumed zero.
- **U:** `OriginalVerticalComponentSupportedFiniteness`: the
  supported native quotient `Q_j=j_*j^*N(C_v)` has finite O_K
  cohomology **in all degrees**. Uses existing `arithmeticCurve_Hq_finite`
  for the original N and positive twist and the generic Noetherian
  `finite_H_X₃_of_short_exact` donor; no finite-flatness.
- **U:** `OriginalVerticalComponentDeterminantClass`: source-level
  genuine vertical determinant **Picard-class** identity via
  `DRR.sheafLambdaClass_exact` with the actual H¹(Q_j)
  retained. The full `SerreLambda.arithmetic_HR_subsingleton`
  donor discharges H²(X,N) without an ambient P¹ restriction.
- **U:** `OriginalVerticalComponentSupportedSheafIso`: canonical
  **over-X** sheaf iso `j_*j^*M ≅ i_*i^*M` using the original
  scheme iso `C_v ≅ (i.ker).subscheme` and existing pullback/
  pushforward-composition donors; not an abstract curve substitution.
- **U:** `OriginalVerticalComponentOriginalSupportedH01`: use the
  existing `PNCoh.HR_linearEquiv_of_iso` and literal component
  closed-immersion comparison to obtain finite H⁰, finite H¹
  and all-degree O_K-linear comparison on the **actual original**
  C_v.
- **U:** `OriginalVerticalComponentOriginalDeterminantClass`: transfer
  native `λ` factor through actual over-X sheaf iso and
  `DRR.modDet_congr`. The intended exact original statement is
  `λ_X(N(C_v)) = λ_X(N) · Det H⁰(C_v,i^*N(C_v)) ·
  (Det H¹(C_v,i^*N(C_v)))⁻¹` in `Pic(O_K)`.
- **U:** `OriginalVerticalComponentOriginalSupportedAmplitude`:
  amplitude [0,1] of the **original** proper vertical supported
  sheaf `i_*i^*N(C_v)` — H²+ vanishes, H¹ remains.

**Next leaf AFTER source verification:** the exact
`η_j M` / `η_i M` map-level naturality square; actual finite
residue-field torsion lengths and `log|H⁰|−log|H¹|` with
`log Norm(v)` normalization; genuine component finite-field RR,
adjunction/vertical intersection and the METRIZED determinant/
arithmetic Euler increment. **Picard-class equality is not a
numerical arithmetic RR or a metrized determinant comparison**.

**Acceptance boundary:** these EIGHT source files have static
no-`sorry`/no-new-`axiom` scans but no local `lean`/`lake` binary,
no executed `#print axioms`, and no CI receipt. They remain **U**,
not checked **R**. Previous verified baseline not changed; the
terminal 1984 RR/Noether/zeta and separate 2021 degeneration are not
claimed complete. Parent gap families 4→3→2→1 remain unchanged.


## Next reverse gap-5 iteration — original unit square + finite residue absolute norm (2026-10-14)

See [the actual changed source and exact donor ledger](Faltings/ORIGINAL_VERTICAL_UNIT_SQUARE_AND_ABSNORM_EULER_2026-10-14.md).

- **U — normalized original restriction unit:** `OriginalVerticalComponentNormalizedRestrictionUnit.lean`
  derives from the already proved `SerreLambda.pullbackUnit_restrict` and
  `DRR.Divisor.exists_unit_factor` a true iso
  `j_*j^*N(C_v) ≅ i_*i^*N(C_v)` satisfying the LITERAL map equation
  `η_j(N(C_v)) ≫ comparison = η_i(N(C_v))`, where
  `i:C_v → C.X` is the actual original component and
  `j=(i.ker).subschemeι`. This does not assume a normalized iso.
- **U — exact LITERAL original quotient:** `OriginalVerticalComponentLiteralOriginalExactRow.lean`
  transports the earlier short exact row by that *unit-normalized* iso,
  giving `0→N→N(C_v)→i_*i^*N(C_v)→0`, whose first map is the
  original ideal-normalized canonical inclusion and whose second map
  is the actual original restriction unit, not an unspecified quotient.
  No H¹=0 hypothesis.
- **IMPORTANT U-level repair:** `OriginalVerticalComponentSupportedCohomology.lean`
  previously composed two `baseHom` maps with incompatible codomains:
  `O_K→Γ(Spec κ(v))` cannot be fed directly to `κ(v)→Γ(C_v)`.
  It now constructs the exact `O_K→κ(v)` map via
  `Scheme.ΓSpecIso` and gives a type-correct source proof of
  `baseHom(i≫C.f) = baseHom(C_v→Spec κ(v)) ∘ rho`.
- **U — actual finite-field H⁰ and H¹:** `OriginalVerticalCohomologyResidueScalar.lean`
  uses this factorization in the ACTUAL `HR` scalar action, with
  pinned `IsScalarTower.of_algebraMap_smul` and
  `Module.Finite.of_restrictScalars_finite` to turn existing
  finite O_K-cohomology into finite κ(v)-dimension. The full
  proper-component H¹ remains present.
- **U — logarithmic residue normalization:** `OriginalVerticalComponentFiniteResidueEuler.lean`
  gives `#H^q=(#κ(v))^(dim_κ H^q)` and
  `log#H⁰−log#H¹=(dim H⁰−dim H¹)log#(O_K/v)` using the EXACT original
  scheme residue field, not an arbitrary q. The tiny
  `OriginalVerticalComponentAbsoluteNormEuler.lean` specializes
  this via Mathlib `Ideal.absNorm` to the actual
  `log( Ideal.absNorm v.asIdeal )` factor.

**New gap-5 first mathematical leaf (source candidate):** identify the
actual reduced proper original component's finite-field Euler
dimension with `deg(L)+χ(O_Cv)`, allowing singular arithmetic genus,
then deduce that degree and genus from SAME original surface
adjunction/intersection. The already-authored Picard-class and
logarithmic residue-cardinality identities are NOT yet metrized
arithmetic degree. Finite/infinite metric compatibility, horizontal
Green norm, and principal-divisor decomposition remain open; terminal
1984 RR/Noether/zeta and separate 2021 degeneration remain open.

**VALIDATION REQUIRED:** all five new Lean modules, their focused
`#print axioms` probes, and the corrected older scalar lemma are
UNCOMPILED. No local Lean/Lake/kernel/CI receipt, no upgrade of U
to R, no new branch or bulk import. First practical blocker is an
actual bounded typecheck before relying on the derived proofs.
The higher parent gaps 4,3,2,1 are unchanged.


## Next reverse gap-5 iteration — any original C_v line + actual Cartier-point Euler (2026-10-14)

See [scoped source/donor/verification ledger](Faltings/ORIGINAL_VERTICAL_FINITE_FIELD_RR_CARTIER_POINT_REVERSE_2026-10-14.md).
This iteration advances the genuine finite-field RR *leaf* from the
earlier special positive-twist Euler formula; it DOES NOT claim the
finite-field RR theorem itself.

**Source U (UNCOMPILED) — exact original geometric finiteness:**

- `OriginalVerticalComponentAnyLineFiniteness.lean` proves (source)
  all-degree finite O_K-cohomology for **every actual locally
  rank-one L on the literal original vertical component C_v**,
  not merely i^*N(C_v). It uses the same original closed immersion
  `C_v→C.X→P^d_{O_K}`, derived properness/compactness/
  separatedness, existing finite affine atlases, closed-immersion
  finite-presentation pushforward and projective coherent finiteness.
- `OriginalVerticalComponentResidueFactorization.lean` extracts
  the already corrected, correctly typed original
  `O_K→κ(v)→Γ(C_v)` factorization to a SMALL geometric import
  without duplicating the original supported cohomology module.
- `OriginalVerticalComponentAnyLineResidue.lean` gives
  `Module.Finite κ(v) H^q(C_v,L)` and actual finite k-field
  cardinal powers for EVERY line. It defines the genuine
  arithmetic genus `p_a(C_v) := 1−χ(C_v,O_Cv)`,
  **without assuming h⁰(O_Cv)=1** or smoothness.
- `OriginalVerticalComponentAnyLineLogEuler.lean` proves
  `log|H⁰(L)|−log|H¹(L)| =
    (h⁰(L)−h¹(L)) log(absNorm v)` for every such L.

**Source U — the non-tautological actual Cartier zero-cycle step:**

- `OriginalFiniteFieldSixTermEuler.lean` proves alternating
  finrank identity for the ACTUAL five k-linear maps in a
  six-term exact sequence, via pinned Mathlib rank-nullity.
- `OriginalFiniteFieldSheafEulerExact.lean` instantiates
  the already developed DRR `H'mapR/extConnR` exactness to
  get genuine sheaf Euler-dimension additivity, with H¹ of
  the quotient retained unless separately proved zero.
- `OriginalVerticalComponentCartierPointEuler.lean`: for an
  ACTUAL affine Cartier zero-cycle `a:Z→C_v` (its real
  immersion ideal locally rank one, not presumed at every
  singular point), derives
  `χ(C_v,L)−χ(C_v,L(-Z))=dim_{κ(v)}H⁰(Z,a^*L)`.
  **Only** the affine support Z has H¹=0; H¹ of the
  full proper C_v is retained.
- `OriginalVerticalComponentCartierPointLogEuler.lean`
  converts that true insertion to
  `Δ(log|H⁰|−log|H¹|)=dim_{κ(v)}H⁰(Z,a^*L)·log(absNorm v)`.

**Source U — donor for degree independence:**

- `OriginalFiniteFieldSemilocalLineDegree.lean` directly
  reuses pinned Mathlib `Subsingleton (Pic A)` for semilocal
  rings to show that a genuine invertible A-module M has
  `finrank_k M=finrank_k A`. It does **not** assume the
  actual `Γ(Z,a^*L)` has been proved invertible yet.

**New smallest genuine finite-field RR leaf:**
show for the actual finite affine zero-cycle `Z` that
`A=Γ(Z,O_Z)` is semilocal and
`Γ(Z,a^*L)` is invertible as an **A-module**, preserving
the SAME base-k action. Then derive
`dim_k H⁰(Z,a^*L)=dim_k Γ(Z,O_Z)=deg_k Z`.
Next prove enough actual Cartier cycles represent all
line bundles on the possibly singular C_v. Only then
assemble `χ(C_v,L)=deg L+1−p_a(C_v)`.
Afterwards remain genuine surface adjunction, original
vertical intersection metric/determinant and global RR;
the wider gaps 4→3→2→1 remain untouched.

**Validation:** all nine new Lean source modules are
UNCOMPILED U, with nine unexecuted axiom probes.
The invalid auxiliary Mathlib import in the
rank-nullity source was repaired against the PINNED
Mathlib tree, and heavy imports of the new finite-field
branch were narrowed. No kernel/CI receipt was obtained,
no full RR certified, no fake degree defined from Euler,
and no donor branch was bulk-merged.


**Same-iteration donor refinement (2026-10-14):** the generic
`OriginalFiniteFieldSemilocalLineDegree` source now also proves
`originalFiniteField_finiteAlgebraInvertible_finrank_eq`:
for ANY finite-dimensional k-algebra A over a *finite* field k,
Mathlib's `IsArtinianRing.of_finite` makes A Artinian, so its
maximal spectrum is finite; the pinned Picard-triviality theorem
then produces `M ≃ₗ[k] A` for ANY genuine invertible A-module M.
**Do not continue rebuilding a separate semilocality proof.**
The first open geometric leaf is only the SAME original
`A=Γ(Z,O_Z)` being finite as a κ(v)-algebra and the SAME
`M=Γ(Z,a^*L)` being invertible over that A, including the
original k-scalar identification. This theorem remains source U
until Lean compiles and the focused audit executes.


## Reverse gap-5 continuation — actual finite Cartier zero-cycle degree (2026-10-14)

Full source, donor and acceptance ledger:
[ORIGINAL_VERTICAL_ACTUAL_CARTIER_ZERO_CYCLE_DEGREE_2026-10-14.md](Faltings/ORIGINAL_VERTICAL_ACTUAL_CARTIER_ZERO_CYCLE_DEGREE_2026-10-14.md).

**Seven new U source modules, no executed kernel acceptance:**

- `OriginalFiniteFieldActualAffineLineSections`: reuses DRR's genuine
  `chartSec_invertible` and the original `lineFrameIso` to
  derive invertibility of the **actual** affine scheme's
  line-sheaf global sections over its own coordinate ring.
  No auxiliary globally free basis.
- `OriginalVerticalComponentActualAffineCycle`: for an ACTUAL affine
  closed `Z→C_v`, properness of the original `C_v→Spec κ(v)`
  and pinned `IsFinite.iff_isProper_and_isAffineHom` prove the
  *same* cycle is finite over `κ(v)`. The actual
  `Γ(Z,O_Z)` is a FINITE ring (possibly nonreduced); and
  `Γ(Z,a^*L)` is an invertible module over that same ring.
- `OriginalVerticalComponentActualCycleDegree`: gives the
  genuine `κ(v)`-linear isomorphism
  `Γ(Z,a^*L) ≃ₗ[κ(v)] Γ(Z,O_Z)` via existing Mathlib
  finite-algebra Artinian / semilocal Picard triviality.
  The ORIGINAL base scalar map is used on both modules.
- `OriginalFiniteFieldDerivedH0Sections`: promotes the existing
  `SheafCoh.H0AddEquiv` (Ext-derived H⁰ equals sections)
  to an original-base-**linear** isomorphism using the
  existing exact `H0AddEquiv_comp_mk₀` naturality.
  No redefinition of sheaf cohomology.
- `OriginalVerticalComponentActualCycleH0Degree`: composing
  the existing DRR supported `H⁰` comparison with those
  two *actual* section isomorphisms identifies
  `dim_{κ(v)} H⁰(C_v,a_*a^*L)` with the **independent**
  scheme-theoretic degree `dim_{κ(v)} Γ(Z,O_Z)`. Therefore
  the previously authored genuine affine-Cartier insertion
  yields **source-level**
  `χ(C_v,L)-χ(C_v,L(-Z))=deg_{κ(v)}Z`, retaining
  potentially nonzero `H¹(C_v,L)`.
- `OriginalVerticalComponentActualCycleLogDegree`:
  upgrades the SAME original insertion to
  `Δ(log|H⁰|−log|H¹|)=deg_{κ(v)} Z·log(absNorm v)`,
  with no arbitrary cardinal or false H¹-vanishing.
- `OriginalVerticalComponentActualCycleLength`: uses pinned
  `Module.length_eq_finrank` to identify
  `deg_{κ(v)}Z=length_{κ(v)}Γ(Z,O_Z)`. The local
  surface-stalk intersection-length decomposition is
  not yet asserted.

**Next smallest mathematical leaf:** global Cartier divisor
generation/moving for arbitrary line bundles on the
LITERAL possibly singular original component `C_v`,
with correct preservation of the line-sheaf and divisor
degree; not every singular point is automatically Cartier.
Then telescope actual point-insertion Euler increments to
`χ(C_v,L)=deg(L)+1-p_a(C_v)`, prove the original
vertical adjunction/intersection link (including residue
degrees and possible fibre multiplicities), and finally
the metrized determinant/arithmetic-degree contribution.
Horizontal Green normalization and original terminal RR,
Noether/zeta and separate 2021 analytic statements remain
mathematically open; parent gap families 4,3,2,1 unchanged.

**Validation:** all seven new modules remain source U.
Their seven `#print axioms` audit files were committed but
NOT executed. No Lean/Lake/kernel/CI receipt is available,
no accepted end-to-end Faltings RR, and no donor branch
was bulk-merged. An independent typecheck is required
before counting the original Cartier point degree as R.


## 2026-10-20: checked actual ordered rectangle comparison

The independent capsule `verification/faltings-ordered-relative-rectangle-comparison-20261020` adds a checked concrete leaf toward relative Čech descent. It proves that the actual rectangles in the original ordered total space are affine, constructs the original projection-linear tensor-to-sections equivalence, normalizes pure tensors to the same global pullback-adjunction unit, and proves both base-open and curve-open restriction compatibility. The ordered endpoint derives quasicoherence from the original locally rank-one frames, for every r including zero and collisions. No distinct-point, H¹-vanishing, equal-rank, or supplied relative determinant assumption is added.

The exact source compiles cleanly; the complete 63-declaration type/axiom audit includes private helpers and generated declarations and uses only propext, Classical.choice, and Quot.sound. This count includes auxiliary/generated declarations, not 63 separate new mathematical theorems. All 117 project prerequisite sources match existing canonical paths byte-for-byte. No new prerequisite, compiled artifact, or unfinished proof candidate is included. See the capsule acceptance and provenance records for exact hashes and bounded receipts.

Remaining: assemble the actual relative Čech chain comparison and acyclicity/cycle-boundary scalar extension, retain the actual derived evaluation map and overlap homotopies, construct finite relative models and determinant descent, then prove the negative-theta/rigidification and metric/arithmetic-degree comparisons. This is not an end-to-end Faltings arithmetic Riemann–Roch theorem. Globalizing arbitrary fibre isomorphisms or coning only H⁰ evaluation and appending a constant H¹ summand remains invalid.

## 2026-10-20: checked actual ordered relative Čech chain comparison

The independent capsule `verification/faltings-ordered-relative-cech-comparison-20261020` constructs the actual chain isomorphism from the standard scalar extension of the original curve Čech complex to original sections on the literal ordered rectangles. It uses the existing alternating nonempty-subset differential (degree q uses cardinality q+1), proves differential compatibility, and retains the original projection-ring actions and global pullback-unit pure-tensor formula. Actual affine-base restriction is proved semilinear with identity/composition, differential compatibility and the comparison square.

The ordered endpoint constructs its finite affine cover from the canonical original projective embedding, proves actual rectangle coverage and nonempty-intersection affineness, and derives quasicoherence from LocallyRankOne. Every r is retained, including zero and collisions. No supplied relative cohomology model or determinant comparison is assumed.

All seven mathematical source modules passed bounded compilation. The complete 104-declaration type/axiom audit includes private and generated declarations and uses only propext, Classical.choice and Quot.sound; these are 42 source-written declarations, not 104 independent theorems. Two modules are compiled import-only adaptations with unchanged mathematical bodies. One inherited unused-section-variable warning is disclosed. Exact hashes bind all 156 existing prerequisites to commit db2b79a90ebc5cfb010172941a413ce642e2feff, without reuploading old prerequisites, compiled artifacts, denied historical files or unfinished candidates.

Remaining: compare this actual Čech model to sheaf/derived cohomology using acyclicity; establish cycle-boundary scalar extension and cohomology-sheaf descent; retain the moving quotient's actual derived evaluation and overlap homotopies; construct finite relative models and determinant descent; then prove negative-theta/rigidification and metric/arithmetic-degree comparisons. Finite cover length is not finite-rank perfection. A global Ext¹ evaluation component may persist, so coning only H⁰ evaluation and appending constant H¹ remains invalid. No arbitrary pointwise-to-sheaf globalization is claimed. This is not end-to-end Faltings arithmetic Riemann–Roch.
