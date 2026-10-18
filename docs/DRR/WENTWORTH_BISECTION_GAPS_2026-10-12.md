# Wentworth remaining gaps — backwards/forwards proof bisection (2026-10-12)

**Branch**: `codex/wentworth-branch`. **Mode**: source-only inspection; no Lean or lake
compilation, no CI, no new branch. Source head inspected initially:
`facc3b22e2a1e08f645c5ee6806d2f3a3f26659e`.

## Bisection procedure

Bisect the desired **original W08 Theorem 1.3** into (I) the final
algebraic recurrence and (II) the original geometric/spectral inputs.
The recurrence is supplied conditionally by
`WentworthReversePositiveGenus.coefficient_for_all_positive_genera`.
The first unproved leaf is the **actual** splitting recurrence and
independently evaluated genus-one anchor, not the recurrence algebra.

Bisect splitting into (II-A) **actual Proposition 5.1**, (II-B) delta
degeneration Theorem 1.7, and (II-C) the independently constructed
Arakelov-Laplacian/Faltings-invariant relation (1.1).
`WentworthReverseAssembly58.separating_recurrence_from_mass_and_curvature`
is a conditional consumer: it explicitly takes `hDelta`,
`hGluing`, `hGluingDefect`, `hDisk`, `hJump`, anomaly limits
`h54,h56,h57`, actual Stokes/curvature and Arakelov mass limits.
The (5.8) normal anomaly algebra correctly includes the -1 term,
but its physical integral inputs are still premises.

Bisect Proposition 5.1 into (A) **jump determinant Cor. 3.6**,
(B) **BFK/Proposition 2.5**, (C) **exact disk determinant**, and
(D) **plumbing Arakelov / Polyakov–Alvarez anomaly Lemma 5.2**.
The source
`WentworthReverseProposition51.logQ_prop51_from_disk_jump_anomaly`
proves the D/J/A constant bookkeeping conditional on the stated
genuine limits; it does not construct any of (A)-(D).

## First genuinely missing producer on each branch

| Gate | Available on existing branch | FIRST unresolved / unsupported link |
|---|---|---|
| R: original real (H^1) DtN core | `WentworthOriginalGeometricH1CoreClosed` proposes a no-lift-premise graph equality, using quartic Euler (H^2) and joint (H^1) limits | **Formal acceptance only**: no kernel elaboration/recursive axioms report for its new chain or source-only completed-trace, real-DtN, Q-operator prerequisites |
| A1: real → complex | `ComplexFibreExteriorContinuationRealRange.complexFibreExteriorContinuationFullRealEndomorphism` gives a bounded real-Haar (E_R^{-1}) with constant-mode law (source candidate) | Construct a canonical **complex-linear** extension to the actual two-sided complex Haar (H), prove its norm, real restriction, and mean-zero compatibility. The true right-factor in `WentworthForwardSignedHaarComposedNuclear` is currently arbitrary |
| A2: geometric jump | Signed two-sided rank-one transfer + composed summability, exact disk model | Identify on the **original geometry** (V(U^-_\epsilon)^{-1}E_R(\epsilon)^{-1}) with the corrected jump operator; prove spectral domain, normal signs, mean-zero projection and the actual Prop. 3.5 relation. Fourier model is not an actual jump operator |
| A3: determinant | Rank-one absolute operator-norm mass (O(\epsilon)); model `det_\zeta(2|D|)/(2\pi)=1/2` numerical identity with classical zeta-special-value premises | Construct trace/Schatten-1 or an equivalent nuclear determinant class, identify *actual* geometric jump remainder in it, prove determinant continuity, zero-mode/length scaling, and the true normalized **Cor. 3.6 limit 1/2**. Op-norm estimate alone is insufficient. Also evaluate/use the model's zeta derivative, currently a premise |
| B1: BFK | `WentworthReverseProposition51` combines supplied gluing factors | Construct actual scalar Laplace operators on the cut surfaces/disks, boundary conditions and their zeta determinants; prove **BFK gluing with zero-mode, area, length and sign** and vanishing gluing defect |
| B2: disk | `diskLogConstant` and its correct algebra | Establish exact Dirichlet disk zeta determinant and its shrinking-radius asymptotic, not merely define the target constant |
| C1: plumbing | `WentworthReversePlumbingTransition49`, shared holomorphic Fay-germ/gluing source, inverse-period block algebra and eventual bounds | Build the **actual compact separating family**, A/B cycles, A-period-normalized holomorphic one-forms, period convergence `Omega_t→diag(Omega_+,Omega_-)`, and actual uniform coefficient germs. No globally normalized family yet |
| C2: metric/prime form | Numerical canonical-density and DCT/mass implications given period/field convergence | Prove genuine prime-form and canonical Green/Arakelov metric expansions up to the moving collar, appropriate derivative estimates and the exact coordinate/volume normalization |
| C3: anomaly | `WentworthReverseNormal58` algebraically derives -1 from supplied Stokes/curvature/masses; `WentworthReverseAnomaly` sums the four terms | Construct the original Polyakov–Alvarez formula on the degenerating family and establish physical (5.4),(5.6),(5.7), plus the actual integral identities, mass limits and flux for (5.8) |
| D: delta/genus anchor | `WentworthReverseGenus` and `WentworthReversePositiveGenus` calculate the recurrence | Actual Faltings delta degeneration (Theorem 1.7), genuine genus-dependent (c_g) relation independent of `wCg`, and **genus-one evaluation** |
| E: broader Wentworth/Addendum | Constants and insertion algebra | W12 framed Alvarez gluing and Addendum actual theta/prime-form/insertion and Deligne determinant-line comparisons, independent of the W08 (c_g) arithmetic |

## Verification/source bisection

Compared active branch tree Git blob IDs with
`verification/wentworth-actual-exterior-smooth-realization-20261011/receipt.json`.

* **272 of 276 receipt-bound project files still match exactly.**
* **Four do not match:** `RequestProject/Geometry/MayerVietorisBridge.lean`,
  `RequestProject/Geometry/P1Laurent.lean`,
  `RequestProject/Geometry/P1Scheme.lean`,
  `RequestProject/SheafCohomology/H0Sections.lean`.
  Historical/replacement blob comparison confirms all four diffs
  are *import-only*: previous `public import Mathlib` was narrowed
  to specific Mathlib imports and all remaining lines were unchanged.
  This is not evidence of a substantive proof change; nevertheless
  **the receipt no longer source-matches the entire current
  dependency set**.
* The reported producer-only 2026-10-12 stability, area,
  multiplier checks are not automatically recursive-axiom audits
  of the canonical branch. `ComplexFibreScalarDirichletStability`
  was noted as byte-different from the locally compiled variant.
* A 12-module source-only check of the newly proposed (H^2\to H^1)
  chain found no missing `RequestProject` imports; a textual
  `axiom` hit was in a COMMENT, not a declaration. This does
  **not** establish elaboration or recursive axiom cleanliness.
* The first next acceptable formal test (if compilation is later
  authorized) should use a **binary dependency slice**, not a full
  repo build: check the completed real-circle/Dirichlet-stability
  producers, then geometric real DtN/Q producers, then three-circle
  (H^2), quartic Euler (H^1), original corrected graph comparison,
  and finally `WentworthOriginalGeometricH1CoreClosedAudit`.
  Identify the first failing half; recurse, fixing imports or
  type errors before interpreting any defect as mathematical.

## Immediate next critical path

**Spectral path** (highest leverage once (H^1) source chain is
accepted): complexify the actual real (E_R^{-1}), prove its
identification with the genuine forward jump factor, and construct
the trace-class/determinant comparison. Do **not** start with the
already-known numerical (1/2) identity.

**Metric path** (independent): produce one actual A-period-normalized
plumbing family whose period and differential coefficients instantiate
the existing Fay/period/DCT consumers. Then evaluate the actual
conformal factor and all anomaly integrals. Do **not** mistake
constant-polydisk Cauchy estimates for existence of such a family.

**Gluing path** (independent): genuine BFK operators/determinants and
Euclidean Dirichlet disk zeta value.

**Final path**: delta degeneration, independent genus-one anchor,
actual (c_g) relation, then instantiate the reverse recurrence.

Nothing in this ledger certifies source-only new proofs as Lean-checked.
