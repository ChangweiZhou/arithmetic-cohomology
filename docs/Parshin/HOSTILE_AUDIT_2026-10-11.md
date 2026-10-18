# Hostile audit after branch consolidation (11 Oct 2026)

This audit was read-only and covers the 6 consolidated branches.

| Branch | Head at audit |
|---|---|
| `main` | `1d46316e` (live `c9532330` at the end of the audit) |
| `codex/parshin-branch` | `98670f14` (live `c3fbbaf1`) |
| `codex/drr-branch` | `e921b52c` |
| `codex/faltings-branch` | `0be68a92` |
| `codex/wentworth-branch` | `7630d571` |
| `codex/mumford-branch` | `19840b75` |

**Scope.** The baselines are main `066be9b` and Parshin `6f40866`. The audit has four parts:
- Parshin new work;
- main and drr-branch, against `docs/DRR/DRR_OPEN_ITEMS_2026-10-10.md`;
- consolidation integrity;
- the Faltings, Wentworth and Mumford branches.

**Method.** No Lean toolchain was available, so audit was done by reading source. Numerical claims were rechecked with SymPy and brute-force scripts. `c3fbbaf1` (the Yuan–DGH audit) landed after the audit started and is **not covered**.

**Global finding.** There is no `sorry`, `admit`, `axiom`, `native_decide` or `implemented_by` in any added `.lean` line on any branch. Every receipt reports only `propext`, `Classical.choice` and `Quot.sound`. No checked statement was found false. The problems are vacuous or encoded hypotheses, naming that claims more than the Lean proves, stale status documents, and gaps in the verification trail.

---

## 1. Ranked problems

### A. Statements that assume their conclusion or were vacuous

1. **`MumfordDictionary` encodes the global Mumford comparison** (`Moduli/MumfordGlue_Dictionary.lean:45`).
   - Its field `trivial_of_principal` says: if the lattice difference of `I0, Pdl, Dd` is principal, then the Mumford system is trivial on every family.
   - The lattices are unconstrained `DetLattice`s. Taking all three equal makes the premise hold, so the field is then the conclusion.
   - Affected results: `global_mumford_comparison`, `globalMumfordTrivialization`, `global_mumford_canonical`, and the new `DRR/MumfordAbsoluteBridge.lean`.
   - In `MumfordAbsoluteBridge`, `kappa` and `delta` are free Pic classes, never identified with ⟨ω,ω⟩ or O(Δ) of the curve. The docstring at line 66 ("not a disguised assumption") is false.
   - DRR P5 is therefore **moved, not closed**.
2. **`MUM_glob_conditional`** (`Moduli/MumfordRigidity.lean:147`) takes the Mumford trivialization `τ_can` as input.
   - Its hypothesis `hunits : ∀ u : Rˣ, u = 1 ∨ u = -1` ranges over the units of each base ring. It fails for ℚ, ℂ and most rings of integers 𝓞_K.
3. **The old `IsometryDegreeBridge` had no inhabitants.** The owner found this: `originalDegreeBridge_false` is in `verification/degree-interface-20261011`.
   - So `noether_shape_of_isometry` was vacuously true, while `drrIsometryLedger` listed it as proved. Our DRR gap list did not flag this.
   - Main replaced it in `f3deb5ad` with scoped data. The new version is a linear rearrangement of its hypotheses.
   - **Merge hazard:** `codex/drr-branch` still carries the uninhabited structure (`ArithmeticDRRIsometry_Lemma5.lean:24`) and the old ledger strings.

### B. Verification trail

4. **Branches were deleted before their checks were recorded.**

   | Branch group | Deleted (UTC) | Validation recorded |
   |---|---|---|
   | DRR sources | 02:12 | 02:25, with compile repair `b06672d3` |
   | Wentworth sources | 02:12–02:14 | "Passed" at 02:20 |
   | Faltings sources | 02:12–02:14 | fix and record at 02:21 |

   The DRR record admits its 9350-job aggregate build failed on one target. **No commits were lost** (item 9).
5. **Claimed builds have no committed log.**
   - No log on any branch for DRR (9350/8278/8846 jobs), Faltings (8310/8049/3102), Wentworth (8326) or Mumford (8063).
   - The Mumford "8063 jobs" equals the job count of an unrelated 9 Oct log.
   - The Parshin consolidation log shows only "Replayed" lines and no fresh "Built" lines.
6. **Local Parshin receipts used a non-official Lean binary.** The wrapper `.verification/fixed-model-build/toolchain/bin/lean` (sha 49a2c5…) delegates to `/private/tmp/.../lean`, not the official elan binary (sha 2974847f…). Neither binary is in the repo, so the receipts cannot be reproduced from it.
7. **CI was cancelled or skipped on the surviving branches.**
   - 63 hosted runs were cancelled.
   - `drr-branch` head `e921b52c` was never checked by CI. Every wentworth-branch run at `c8fe0a67` was cancelled.
   - Main has 8+ commits marked `[skip ci]`.
   - `faltings-check.yml` skips build and audit unless run manually with `allow_geometric_rebuild=true`.
8. **Modules with no in-repo receipt.**
   - **M2 heat:** ActualHeatConjugacy, ActualHeatEigen, ActualSpectrum, Resolvent*, LaplacianEigen{Reverse,Equiv}, Transported*, HilbertBasis*.
   - **Faltings:** DiagonalFrameCovariance, GreenDiagonalAsymptotic, M5ActualChart*.
   - **Wentworth:** FourierGreen*, TransferNuclear*.
   - **Parshin:** KaehlerPresentationMap / JacobianPresentationAudit after the merge.
   - Several Parshin audits only `#print axioms` selected endpoints, and do not fail on bad axioms.
9. **Consolidation integrity: no loss.**
   - All 101 recorded source refs are ancestors of a surviving branch, as are all PR heads and every SHA we had (`6f40866`, `c557f3c3`, the Petri branches, the double-conic branches, the `research/picard-*` branches).
   - Main commits `a3b00ad`, `58c2c69`, `e40dd3c` and `066be9b` are still ancestors of main. All pushes were fast-forwards.
   - Exception: 30 non-Lean files of `iteration-8` (plans and JSON receipts) exist in history only. This is disclosed.
10. **`codex/mumford-branch` holds no Mumford work.** It is main `e8c6db28` plus 4 Parshin commits, and is 88 commits behind main.
11. **Branch divergence.** Main lacks results the branches call validated:
    - drr-branch: actual heat trace, fraction-field lattices, `GagaDeterminantCech`, `MumfordS4*`;
    - faltings-branch: `StructureSheafUnitMetric`, `ComplexFibreUnitLineBridge`.

    All topic branches carry the pre-repair `ComplexFibreAreaScalingLaplacianEigen.lean`, which main repaired in `bc7b09ea`.

### C. Naming and documentation that claim more than the Lean

12. **"Actual" or "genuine" wording on generic or tautological statements.**
    - Main heat-trace commits `85b5ed39`, `d139d068` and `60abe202` concern lemmas for an arbitrary bounded `T`.
    - Faltings "genuine O_X unit" (`StructureSheafUnitMetric`) reduces to `map_one` on global constants.
    - `ComplexFibreCanonicalScalarMetric` is the constant function 1.
    - Parshin `parameterPetriIdeal := span{X}` is documented as the "actual weighted-Petri ideal".
    - `homogeneous_boundary_certificate` is a `ring` identity.
    - `IntegralQuotientDatum.character_sum_zero` is documented as "proved and transported" but is a structure field.
13. **The M5 Green sign is enforced only in prose.**
    - `M5ArakelovGreenData.green` is any symmetric, mean-zero function, so `-green` is an equally valid instance.
    - The Lean headers and `docs/FALTINGS_1984_M5_GREEN_BRIDGE_2026-10-10.md` disagree on g = log G versus g = −log G.
14. **Stale status documents.**
    - **Quadratic normality:** `6fcece95` and `PICARD_SERRE_NODE…:171` say it is open. But `PicardNodeWeierstrass/Normality.lean:41 completed_node_integrallyClosed` is proved and audited on parshin-branch. Conversely, `ceeb8fd0` and `bfab991b` announced it before their code compiled; it was repaired in `4d0087d4`.
    - **Double-conic Kähler (understated):** `618c737e` calls Ω ≃ A an open gate. `KaehlerTangentDerivation.tangentDerivation` already gives δ(y)=T, δ(u)=J, δ(z)=4yu, so Ω ≃ A is a short assembly from it.
    - **GAGA:** `docs/DRR_GAGA_MUMFORD_BRIDGE_2026-10-10.md` on main still says "no success recorded", although `DRR_ZETA_WENTWORTH_GAGA_MERGE` lists the audit.
    - **Faltings:** `docs/FALTINGS_1984_DIAGONAL_RESIDUE_CHART_2026-10-10.md:43` says "keep draft", but PR #46 was merged.
    - **Wording:** `26af41d6` calls the Ciani (M') "genuinely all-parameter … no undefined error term". It is conditional on paper-level (A), (D), (K), Noether and Wilms.
15. **`517c29dc`, the κ₂ step.**
    - The doc goes from d_C(e) = Σd_i + θ − 2 to κ₂/log 2 = −6 + θ for v₂(a) < 0. The displayed formula gives k − 6 + θ.
    - The missing term −v₂(v) appears only in `sources/.../DYADIC_HODGE_VIA_ELLIPTIC_TRACES.md:116`.
    - `denominator_parameter_correction` inserts −k without derivation.

### D. Our own record

16. **The G22 "correction" was wrong in scope.**
    - It is in `PETRI_SUPPORT_CERTIFICATE_2026-10-10.md` §5, and `c557f3c3` copied it into `FOURTH_SCAN.md:211`.
    - The original line concerns the family a = 5^m. There |a − c|₂ is constant for every listed c: |5^m|₂ = 1 and |5^m ∓ 1/√2|₂ = |5^m ∓ i/√2|₂ = 2^{1/2}.
    - The counterexample a = 2^k is not on that family. The only valid point is that "therefore the 2-adic terms are bounded" was never proved.
    - The record is corrected below.
17. **The other corrections in `c557f3c3` to our Petri record are right.**
    - The R1/R2/§2.3/§3/§6 claims are now marked conditional on the stable-lattice identification.
    - R4 now reads "sum over odd primes", not prime-by-prime.
    - "Pole" now reads "zero" at a = ∞.
    - The `LedgerRelations` docstring now reads 2c, not 24c.

---

## 2. Correct as checked (no action)

- **Faltings.**
  - The δ model is −6 log det Y + ((4g−1)/(3g))·s.
  - The node slopes are 4g₁g₂/g, giving 8/3 at a separating node and 11/9 at a nonseparating node for g = 3, with s = −log|t|.
  - Cauchy charge: ∫(c/z)∂̄φ = −πcφ(0).
  - The three-chart Green cocycle is sound. It is conditional on the leading-limit hypothesis `hLeading`.
- **Wentworth.** These hold as stated, conditional on a supplied `Q` with `GreenPositive Q` (no Dirichlet-to-Neumann operator is constructed):
  - Lax–Milgram coercivity;
  - ‖A⁻¹‖ ≤ 1 + 2‖Q‖;
  - ‖D_ε‖ ≤ 2ε/(1−ε)³.

  Still missing: the opNorm of the harmonic extension, and any trace-ideal bound.
- **Ciani.**
  - `evenQuarticJ` = 6912I³/(4I³ − J²).
  - j₁ = j₂, since σ and τσ are conjugate.
  - The moduli bounds (j ≤ 16·61³/9).
  - The dyadic c ≤ 16, on 109,429 pairs.
  - The constants: CH ≈ 93.914 < 94, CW ≈ 191.79 < 192, −L3 ≈ 75.82 < 76.

  Quotient switching uses the second group {1, τ, alt, τ·alt}, and `hfinite` must hold for it; this is unstated. The geometric inputs are hypotheses: `hheight`, `hmod`, `hfinite`, Noether and Wilms.
- **Completion and torus.** The geometric step is the hypothesis `hzero`. All three elliptic quotients have v₂(j) = 6, so they have potentially good reduction at 2.
- **Néron/Klein-four.**
  - The residue matrices satisfy 1+τ+σ+τσ = 0, with det = 4.
  - f₋*β₋ = α_X − α_Z.
  - d_i = −v₂(Δ_i)/12.
- **Compensation.** `exact_ledger`, `odd_compensation` and B2 ≤ −½ log 2 hold numerically on all coprime 1 ≤ u < 200, 0 ≤ v < 200. The Petri identity H_odd = D0_odd/8 − ½ log 2 − ¼ log(1 − 1/4a⁴) − v₂(a) log 2 matches `OddCompensation.exact_ledger`.

---

## 3. DRR item status (update to `docs/DRR/DRR_OPEN_ITEMS_2026-10-10.md`, main `066be9b` → `1d46316e`)

| Item | Change |
|---|---|
| I1–I3, I5, I6, I8 | unchanged; no file in their modules changed |
| I4 | unchanged; drr-branch `unitSerreLambdaEquiv` composes the embedding-dependent `SERRE_lambda` |
| I7 | unchanged. `correctedMumfordTrivialization` (`Mumford/CriticalPathLocalGlobal.lean`) is a consumer, and the hypothesis `hOrders` (ord_v μ = δ_v) is supplied |
| M1 | unchanged. Cyclic and Hilbert–Schmidt heat-diagonal lemmas are generic and not applied to the degree-one operator |
| M2 | **reduced.** The eigenvalue law holds for the actual T*T with density cA: forward and reverse eigen, eigenspace equivalence and finrank, and the heat conjugacy H_cA(t) = U H_A(t/c) U⁻¹. Open: `constructedZetaDeterminant_ratio_scaling` still takes `hscale`. The actual trace identity is on drr-branch only, with its CI cancelled. The heat operator is defined spectrally on a chosen eigenbasis |
| M3 | unchanged |
| M4 | **reduced, conditional.** H⁰ needs `hrank`, which carries the content. H¹ needs `SerreGagaPairingData`, which does not tie its pairings to Serre duality. Nothing is instantiated |
| M5, M6 | unchanged |
| M7 | unchanged in substance; ρ is supplied and G is not tied to Δ_Ar |
| M8 | unchanged; one vacuous predecessor removed (problem 3) |
| M9 | more sequence-space lemmas; not linked to actual fibres |
| P3, P4, P6 | unchanged |
| P5 | moved into `MumfordDictionary` and the free κ, δ (problem 1), not closed |
| **New** | P9: `MumfordDictionary` encodes its conclusion. P10: `MUM_glob_conditional` uses a false-in-general `hunits` and takes `τ_can` as input |

---

## 4. Concrete fixes, in order

1. **Mumford encoding.** Either constrain `I0, Pdl, Dd` to be the fibres of `M.hodge`, `M.deligne` and `M.discriminant`, or rename the results conditional. Tie `kappa` and `delta` in `MumfordAbsoluteBridge` to the Deligne pairing and the discriminant of `C`.
2. **drr-branch degree bridge.** Delete the old uninhabited `IsometryDegreeBridge` and its ledger strings before any merge with main.
3. **Build evidence.** Commit build logs for the consolidated DRR, Faltings, Wentworth and Mumford builds, or rerun them on hosted CI with the official toolchain. Make the faltings-check build run by default. Replace `#print axioms` endpoint checks with failing audits.
4. **Stale documents.** Update the status records named in problem 14.
5. **Double conic, Ω ≃ A.** Assemble it from `tangentDerivation`; the formula is δθ = PT + QJ = 1.
6. **`517c29dc` κ₂.** Add the step κ₂ = (d_C − v₂(v))·log 2.
7. **M5 Green sign.** Add a sign or singularity constraint to `M5ArakelovGreenData`, and fix the doc's convention (g = log G versus −log G).
8. **`codex/mumford-branch`.** Retire it, or rebase it on main with actual Mumford work.

Scratch scripts were not committed. They are listed in the agents' reports: `audit_parshin/{ciani,dyad,oddc,rcpt}.py` and `audit_main/`.
