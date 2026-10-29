# Deligne paper formalization — ACTIVE: hostile interface audit response

Source inspection on Mumford `edfda8ce9` plus the uncommitted normalization
work, 2026-10-28. This is a scope/type audit, not a fresh kernel receipt.
Full §§1–11 remains mandatory. Standalone arithmetic DRR beyond the paper
is excluded by the user's scope; no smooth-family statement is promoted to
an integral bad-reduction theorem. IUT and Muse are outside this response.

| Finding | Verified source/type boundary | Required gate / verdict |
|---|---|---|
| S4 derived meaning | `ProjectiveFiniteness/ArithmeticModel.lean::projectiveCurve_OKModel` exports H0/H1 comparisons. `BaseLinear/OKModel.lean::OKGeomModel` is a `FiniteProjectiveModel` with `toC` and two-term `quasiIso` to the actual Čech differential, stronger than two unrelated abstract cohomology isomorphisms. `curve_OKModel` does not use relDimOne. `SheafCohomology/H2Vanishing.lean::H2_subsingleton_of_trivialOn_affine` proves only H² vanishing on trivialized affine opens. | CORRECTED BY BROADER EXISTING-DONOR INVENTORY: `SerreLambda/ArithmeticAmplitude::arithmetic_HR_subsingleton` already proves all-q≥2 original-curve vanishing, and `CommonCechFiniteModel::commonCechModelToFullZ_quasiIso` supplies an actual full-complex quasi-isomorphism. Current owner bytes match accepted October10 receipts; required current269-owner dependency closure is now revalidated (188 fresh affected builds/81 qualified leaves,14 ordinary/type reports). The precise derived RΓ/determinant interpretation and attachment to actual consumer maps still require inspection. The original H0/H1 interface alone is insufficient. See `DELIGNE_DERIVED_DONOR_REUSE_2026-10-28.md`. |
| Virtual category | `Deligne/DetData.lean::FPModN.hr : HasRank M n`; `VirtualObjects.lean::VObj.gen` uses one n. | CONFIRMED SCOPE: constant-rank finite projectives. Product-ring modules of unequal component ranks are not covered. For the connected arithmetic base use an actual constant-rank producer; do not claim arbitrary disconnected V(Vect). No locally-constant-rank expansion is requested. |
| Pairing carrier | `DetPairing.lean::pairDet O L M LM` is the determinant cross-effect of four independent CBun objects. | CONFIRMED OPEN: geometric unit identification, tensor-product identification, actual RΓ determinant comparison, and restriction compatibility at the intrinsic pairing interface. Generic algebraic cube naturality does not close these. |
| Descent | `CanonicalPairing.lean::presBiadd_indep` keeps the same overlap unit t. `PairDivisorN.lean::pairDetDivisorN_remodel` changes perfect models of fixed CBun objects. | CONFIRMED OPEN: nonconstant frame-change square, change-of-cover square and base-change square of the same intrinsic geometric pairing/map. These are separate from moving-section or model independence. |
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
