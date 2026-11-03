# Deligne paper formalization — ACTIVE: hostile interface audit response

Source inspection on Mumford `edfda8ce9` plus the uncommitted normalization
work, 2026-10-28. This is a scope/type audit, not a fresh kernel receipt.
Full §§1–11 remains mandatory. Standalone arithmetic DRR beyond the paper
is excluded by the user's scope; no smooth-family statement is promoted to
an integral bad-reduction theorem. IUT and Muse are outside this response.

| Finding | Verified source/type boundary | Required gate / verdict |
|---|---|---|
| S4 derived meaning | `ProjectiveFiniteness/ArithmeticModel.lean::projectiveCurve_OKModel` exports H0/H1 comparisons. `BaseLinear/OKModel.lean::OKGeomModel` is a `FiniteProjectiveModel` with `toC` and two-term `quasiIso` to the actual Čech differential, stronger than two unrelated abstract cohomology isomorphisms. `curve_OKModel` does not use relDimOne. `SheafCohomology/H2Vanishing.lean::H2_subsingleton_of_trivialOn_affine` proves only H² vanishing on trivialized affine opens. | CORRECTED BY BROADER EXISTING-DONOR INVENTORY: `SerreLambda/ArithmeticAmplitude::arithmetic_HR_subsingleton` already proves all-q≥2 original-curve vanishing, and `CommonCechFiniteModel::commonCechModelToFullZ_quasiIso` supplies an actual full-complex quasi-isomorphism. Current owner bytes match accepted October10 receipts; required current269-owner dependency closure is now revalidated (188 fresh affected builds/81 qualified leaves,14 ordinary/type reports). The new explicit localized original map and unique SAME-target derived model comparisons are checked in5b54d4585/77d9cca2e. The separately specified RΓ/determinant consumer and canonical cover/base-change attachment remain separate. The original H0/H1 interface alone is insufficient. See `DELIGNE_DERIVED_DONOR_REUSE_2026-10-28.md`. |
| Virtual category | `Deligne/DetData.lean::FPModN.hr : HasRank M n`; `VirtualObjects.lean::VObj.gen` uses one n. | CONFIRMED SCOPE: constant-rank finite projectives. Product-ring modules of unequal component ranks are not covered. For the connected arithmetic base use an actual constant-rank producer; do not claim arbitrary disconnected V(Vect). No locally-constant-rank expansion is requested. |
| Pairing carrier | `DetPairing.lean::pairDet O L M LM` is the determinant cross-effect of four independent CBun objects. | CONFIRMED for that generic interface. The new `arithmeticPairingLine` fixes literal O and sheafTensor in the actual native lambda carrier; its negative-Cartier and ordinary unit maps now pass the21-report628-owner receipt. Identification with the full normalized intrinsic graded pairing/cube and restriction/base-change compatibility remain open; the generic CBun cube alone does not supply them. |
| Descent | `CanonicalPairing.lean::presBiadd_indep` keeps the same overlap unit t. `PairDivisorN.lean::pairDetDivisorN_remodel` changes perfect models of fixed CBun objects. | PARTLY SUPERSEDED: the full fixed-CBun16-frame SAME-cube square is checked. Native arithmetic cover determinant composition/identity and transported Serre source/target/anchor squares are freshly checked in the21-report receiver receipt. The normalized intrinsic geometric pairing/cube still needs its actual frame/cover/base-change identification; these separate producers are not inferred from abstract model independence. |
| Mumford constant 12 | Primary §9.7 constructs Ic², §9.8 factors λ; §9.9 invokes Mumford λ(O)^12 ≅ ⟨ω,ω⟩. | CONFIRMED INDEPENDENT GATE: construct/prove MUM-global without assuming 9.9 or an equivalent endpoint. Ic²/9.8 cannot replace it. The ledger's previously open Mumford row remains open. |
| Smoothness/integral attachment | Primary9.9 assumes proper smooth family with geometrically connected fibres. `FieldCover.lean::P1Cover.ofField` concerns k[x], not O_K[x]. | CONFIRMED: exact hypotheses must be discharged on each requested smooth generic/complex fibre. Any integral statement actually consumed by paper/glue needs its own original-carrier lattice/trace/descent proof. Optional P1Cover expansion does not erase that gate. DISPUTED SCOPE: standalone bad-reduction arithmetic DRR is not a requested final deliverable. |
| Dualizing comparison | Published Jorgenson `OmegaAdjKaehler/GlobalIso.lean::omegaAdjKaehlerIso` compares the actual line sheaves on C_sigma. | CHECKED COMPLEX-FIBRE ONLY: integral derived duality, finite-prime lattices, trace normalization and torsion behavior remain separate. No inference through a vertical twist is allowed. |
| Metric adapters | DRR `ActualLineNormDefect.lean` receives f. Historical `quillen_anomaly_eq` is a rescaling identity, and proportionality-based norm comparison receives that proportionality. | CONFIRMED CONDITIONAL ALGEBRA: no canonical f, Quillen metric, anomaly theorem or isometry is constructed by these lemmas. Same-map geometric normalization and actual metric comparison remain open. |

## Concrete active proof and reuse

The next algebraic construction is normalized (7.4.1) cube model naturality,
then Ic²/(9.8.1), without calling those results Theorem9.9. Generic cube
arrows check; the actual CBun receiver is unaccepted while it exceeds the
default elaboration limit. No limit has been raised and no endpoint assumed.

The shared Faltings consumer separately needs exact scalar normalization
of the already-published complex-fibre e. New local work derives normalized
coordinates in every actual original AdjunctionChart and the raw dφ/δφ
formula from that same map, before residues, trace-dual lattices or metrics.
This does not establish integral duality or the final residue isometry.

Existing exact donors are reused bidirectionally: native Cartier-line H0
finiteness/projectivity/localization and finite norm/determinant theory feed
Faltings; its actual original coefficient/J/nonzero-J and square-CI trace-dual
producers feed our required residue normalization. Neither final RR theorem
is an input. The remaining original finite-order local-to-global residue
lattice identification is explicitly not supplied by an abstract CI theorem.

## Later checked corrections/progress

The full normalized cube now has checked8-model transport and the fixed-module
16-chart-frame square. These are genuine same-map results, not original-scheme
carrier attachment or change-of-cover/base-change. The higher-vanishing claim
above was corrected after locating existing accepted SerreLambda amplitude/
full-Čech donors. Their required current closure is now revalidated without
re-proving them (see the exact derived-donor receipt). Independent Mumford and exact geometric/derived consumer
normalization remain explicit, as do all numbered paper obligations.

### Original unit/tensor and Cartier receiver checked

`ArithmeticPairingCarriers` fixes the LITERAL structure sheaf and tensor
product in the native arithmetic lambda cross-effect. Its negative-Cartier
comparison is induced by the actual O(-E) tensor N → N(-E) multiplication
isomorphism and the existing nonacyclic geometric insertion, retaining full
integral H1. `ArithmeticLambdaIsoCoherence` proves identity/composition/inverse
for the actual coefficient-induced lambda transport. `ArithmeticPairingUnit`
constructs the ordinary unit map and exact evaluation formula; the geometric
unit square is independently checked in `ArithmeticTensorUnitNaturality`.

The receipt `codex-deligne-arithmetic-pairing-20261028` binds628 source/object
owners:297 additional affected focused builds, six narrow fresh owners,269
validated existing groups rechecked,56 unaffected leaves with post-build Lake
hash checks, and21 fully qualified ordinary/type reports. Six reports directly
audit the arithmetic cover determinant and source/target/anchor transport
coherence. One inherited owner needed local coordinate-constructor opacity and
explicit actual LambdaLine endpoints; all three declaration statements are
text-identical. Its original failure and exact repair diff are preserved.

These are ordinary native line maps. The full normalized graded pairing/cube,
intrinsic associativity/symmetry/disjoint-divisor normalization, and actual
cover/embedding/base-change comparison for that SAME pairing remain open.
The standalone ordinary unit covariance draft is still unaccepted. The
independent constant12 Mumford input before9.9 and actual metric comparison
remain separate. Full Deligne paper formalization — ACTIVE.

### Coefficient scope of the native surface model

“All-q vanishing” means all cohomological degrees q≥2 for the stated
coefficient, not all vector bundles. The checked
`ArithmeticAmplitude.arithmetic_HR_subsingleton`,
`CommonCechFiniteModel.commonCechFiniteModel` and native
`arithmeticLambdaLine` require `LocallyRankOne L`.
`ProjectiveFiniteness.ArithmeticCurve.arithmeticCurve_Hq_finite` takes genuine
rank-one local frames (`ModuleTrivialOn L U`). The generic PN
finite-presentation cohomology-finiteness donor already exists and must be
reused. Actual higher-rank vector-bundle lambda/RΓ attachment on the original
arithmetic surface remains required by paper7.2 and9.7/9.9; constant-rank
projective-module algebra alone does not supply a vector bundle on C.X. This
is a full-paper obligation within the surface scope, not an arbitrary-base
or standalone arithmetic DRR expansion.

### Checked actual higher-rank coefficient amplitude (2026-10-29)

`ArithmeticQuasicoherentAmplitude.arithmetic_quasicoherent_HR_subsingleton`
now proves all-q≥2 vanishing for any genuine quasicoherent coefficient on
the original arithmetic surface. `ArithmeticBundleAmplitude` produces its
finite-presentation and quasicoherence hypotheses from actual pointwise
restriction isomorphisms to finite free sheaves, allowing locally varying
rank, then derives `arithmeticBundle_HR_subsingleton`. These are default-limit
producers with six clean ordinary exported-type/recursive axiom reports;
their exact268-owner closure reuses266 published b461 source/object owners
and adds two freshly checked owners. Receipts are
`verification/codex-deligne-{quasicoherent,bundle}-amplitude-20261029`.

Thus higher-rank coefficient vanishing is no longer an open gate. Actual
higher-rank cohomology finiteness/perfect model, normalized RΓ/determinant
attachment, intrinsic pairing/cube/descent, independent constant12 Mumford
and metric comparisons remain open. Full Deligne paper — ACTIVE.

### Checked actual tensor-unit transport square (2026-10-29)

`ArithmeticPairingUnitTransport` proves the native lambda tensor-unit
transport square from the actual sheaf square and coefficient-induced
composition, plus its all-input formula and actual pairing change-map
constructor. Three ordinary exported-type/recursive reports are clean,
with626 bound source/object owners (one new default-limit owner,625
rechecked b461 owners). The receipt explicitly records a Lean4.28 optional
premise-index export panic and the documented metadata-only exclusion of
two new theorem basenames; the accepted fresh build/audit are panic-free.
Actual declarations, kernel checks and limits are unchanged by that index
exclusion. The final ordinary unit cancellation remains an unaccepted local
draft, and full graded pairing/cube/descent/Mumford/metrics remain open.
Full Deligne paper — ACTIVE.

### Checked full ordinary unit covariance (2026-10-29)

`ArithmeticPairingUnitNaturality.arithmeticPairingUnitLeft_naturality`
now proves equality of the two FULL ordinary native unit maps under the
actual coefficient sheaf isomorphism, with the produced tensor-unit lambda
square and contragredient inverse-lambda transport. No compatibility or unit
trivialization endpoint is supplied as a premise. A private abstract canonical
evaluation calculation is instantiated with the five actual determinant
carriers before matching the native goal. Four ordinary exported-type/axiom
reports are clean, with627 bound source/object owners: one fresh default-limit
owner, the published8463b9640 square and625 rechecked b461 owners. The accepted
producer/audit are panic-free; the documented optional premise-index exclusion
adds only the new theorem basename and changes no kernel checks or limits.

The ordinary unit covariance gate is CLOSED. Full graded pairing/cube,
intrinsic symmetry/associativity/disjoint-divisor normalization and geometric
descent, higher-rank cohomology finiteness/perfect determinant attachment,
independent constant12 Mumford and same-map metrics remain OPEN. Full Deligne
paper formalization — ACTIVE.

### Checked original finite-divisor tensor/H0 receiver (2026-10-29)

`ArithmeticCartierTensorSections` exports the actual B-linear tensor
equivalence on the literal original finite Cartier E, B=Γ(E,O), from
original L/M common frames and actual tensor/pullback sheaf maps. The
constructor chooses those common frames from genuine
rank-one L/M, with no tensor/H0/determinant equivalence supplied. It also
constructs the map into the ORIGINAL HR degree-zero cohomology receiver
and proves its exact triangle with the accepted H0/global-section map.
This reuses the existing internal geometric arrow of `curveNormLine_tensor`
without importing its broad uncompiled facade or substituting a Pic equality.
Four ordinary/type reports are clean;164 exact source/object owners comprise
one fresh default-limit owner and163 rechecked b461 owners. The actual
map is checked; independence from the chosen common frames and the global
integral determinant norm map are NOT yet conclusions. Intrinsic graded
cube/descent, independent Mumford and metrics remain open. Full Deligne
paper formalization — ACTIVE.

### Checked intrinsic original Cartier tensor comparison (2026-10-29)

`ArithmeticCartierTensorComparison` constructs the frame-free original
C/E tensor-pullback comparison from the actual adjunction/sheafification
units, and proves its exact unit and pure-section normalization. The
public interface contains literal original sheaves/maps, with no private
helper endpoint or supplied comparison/inverse. It privately reuses the
existing `ProductFactorSwapGeometry.TensorPullback` map bodies; scalar
verification is factored through abstract bilinearity before explicit
native instantiation. No broad product-Cech owner is imported or migrated.
Five ordinary/type reports are clean, including the existing tensor-section
restriction donor, with285 bound source/object owners: two fresh default-limit
checks (one unchanged donor and one new source), the published864c1d05c
receiver and282 rechecked b461 owners. All accepted logs are panic-free.
The map and normalization are checked; its isomorphism for rank-one inputs,
equality with the chosen-frame Γ tensor arrow and frame independence,
global determinant norm, graded cube/descent/Mumford/metrics remain OPEN.
Full Deligne paper formalization — ACTIVE.

### Checked SAME-frame square and genuine Cartier tensor isomorphism (2026-10-29)

`ArithmeticCartierTensorFrames.arithmeticCartierTensorComparison_frame_square`
proves that the intrinsic map followed by the actual pulled-factor tensor
frame equals the actual pulled ORIGINAL product frame. The proof uses actual
adjunction injectivity and original chart unit generators; no compatibility
square or inverse is an input. Genuine rank-one coefficients then produce
`arithmeticCartierTensorComparison_isIso`, the actual isomorphism and its hom
identity. `arithmeticCartierTensorIsoOn_independent` identifies the WHOLE
sheaf isomorphisms produced by any two original common frames, because each
hom is the same intrinsic map. Eleven ordinary exported-type/axiom reports
are clean;286 source/object owners are bound (one fresh default-limit owner,
285 rechecked published62a owners), with panic-free logs.

This closes the actual sheaf comparison and its presentation independence.
The chosen Γ tensor/H0 receiver still requires the intrinsic-section-unit
triangle before its own frame independence is claimed. Global determinant
norm, graded cube/descent, higher-rank perfect determinant attachment,
independent constant12 Mumford and same-map metrics remain OPEN. Full Deligne
paper formalization — ACTIVE.
