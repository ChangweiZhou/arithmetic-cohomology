# Session result 2026-10-22 (c) — recovery bundle, Gate A3 gluing of the root cover

Stage 1 is **NOT complete**. Gates A, B, C, D all remain OPEN at their closing theorems.
Nothing here proves Cor. 3.12, E1/E2, the F transfer, or ABC, and nothing here is a claimed gap or
counterexample in IUT.

## 1. Recovery bundle (done first, before proof work)
`ARISTOTLE_RECOVERY_BUNDLE_20261022.md` (repository root) carries, as a fenced JSON block, the exact
UTF-8 text and SHA-256 of every `.lean` file created or modified since checkpoint `c6edc5b`
(comparison against the `SOURCE_TEXT.json` manifest), every file of the current Gate-A source
closure that differs from that checkpoint (this includes `GateAOriginalDegreeOneLine.lean` and
`GateACuspLocalEquation.lean`), the Gate-A checker, the generator scripts
(`scripts/make_recovery_bundle.py`, `scripts/gate_a_closure.py`), the session notes and a derived
check-status summary (`RECOVERY_CHECK_SUMMARY_20261022.json`). Raw checker logs and raw
invocation records are not copied into the bundle; they remain as individual tracked files.
All other files of the Gate-A closure (206 at bundle time) are byte-identical to the checkpoint.

## 2. New modules (all in `workers/hull-quotient/`; isolated Gate-A checker PASS; no `sorry`;
## axioms only `propext`, `Classical.choice`, `Quot.sound`)

| Module | Main results |
|---|---|
| `GateACuspRootCover.lean` (abstract, Oka + Mathlib) | `CuspSectionData` (line cocycle `c`, coefficients `θ_i`, `θ_i = g_ij^N θ_j`); `rootCover W` = compatible families in `Γ(W∩V_i)[t]/(t^N-θ_i)` glued by `t_j = g_ji t_i`; restriction ring maps `rootCoverRes` with `rootCoverRes_id/comp`; `structureMap`; `μ_N` action `coverAction` (`coverAction_mul/one/res/structureMap`); **local form** `localIso : rootCover W ≃+* Γ(W∩V_k)[t]/(t^N-θ_k)` for `W ≤ V_k` |
| `GateACuspRootCoverSheaf.lean` (abstract) | coordinates `coord` (`coord_localRes`), locality/gluing of local root algebras, **sheaf condition** `rootCover_existsUnique_gluing` |
| `GateACuspRootCoverGraded.lean` (abstract) | `negLine k` = twist of `𝒪` by `(c⁻¹)^k` (`L^{⊗-k}`); `coord_chartChange`; **graded decomposition** `gradedEquiv : rootCover W ≃+ ∏_{k<N} Γ(W, L^{⊗-k})`, `gradedComp_structureMap_mul`, `gradedComp_res`, `gradedComp_coverAction` (`ζ^k` on degree `k`) |
| `GateAOriginalCuspRootCover.lean` (actual chain) | `cuspSectionData` on the SAME actual chain (`nodeOpen`, `linearCocycle`, `signedCoefficient`, compatibility derived from `signed_compatibility` + `powerCocycle_eq_pow`); `RootCover`; `rootCover_existsUnique_gluing`; `negLine_eq` (pieces are `L^{⊗-k}`, `L = degreeOneLine`); `rootCoverGraded`; `nodeIso`; `nodeChartHom` from the checked `GateANodeCuspRoot.OriginalNodeRootAlg` (completed node ring) into the glued cover, `nodeChartHom_root`, `nodeChartHom_action` (μ_N-equivariance) |

Also checked this session (drafts left by an earlier failed run, now PASS):
`GateACuspRootSymmetry.lean` (unchanged bytes) and `GateANodeCuspRootShift.lean` (repaired:
explicit base parameters, proof of `nodeShift_backward`).

Command (from `verification/source-faithful-restart`):
```
python3 workers/hull-quotient/check_gate_a_formal.py <Module>
```
Environment: no build caches were present; the needed non-Mathlib library/package modules of the
Gate-A closure were built with one targeted `lake build` of explicit modules (no default/full
build), the 59-module vendor closure was rebuilt with `build_inversion_chain_vendor.py` (its own
hash assertions against the recorded olean hashes passed), and the ordinary prerequisite with
`local-continuation-20261020/check.py --historical-deps ActualNativeTateBase`. Previously accepted
Gate-A modules were re-checked by the checker where their key/olean were absent. Historical
dependency artifacts are reused where hash records match; this is not a fresh certification of
every historical dependency context.

## 3. What is now closed in Gate A3
On the SAME actual inversion-glued formal root chain, the local `N`-th root algebras of the
constructed cusp section `signedCuspSection : O ⟶ L^{⊗N}` (`L = degreeOneLine`) are glued into a
sheaf of `𝒪`-algebras `R` (the relative root cover): ring structure, restriction, sheaf condition,
local form on every node, graded decomposition `R = ⊕_{k<N} L^{⊗-k}` and the `μ_N` action
(grading by characters), plus the comparison with the checked completed-node root algebras.

## 4. Boundary (unchanged, explicit)
* `degreeOneLine`, the chain, its cusps and `signedCuspSection` are CANDIDATES: they are not
  identified with EtTh's `L_N`, `Y_N`, cusps, `s1`, and `R` is not identified with EtTh's `R_N`.
  The vertical quadratic tau section and this cusp section remain distinct objects.
* `R` is formal: the root torsor is étale only off the cusp divisor, which is not inverted here;
  no analytic generic-fibre domain is constructed.
* Not constructed: the second (theta/Kummer) action on `R` (only the ring-level node shift lift
  `GateANodeCuspRootShift` exists; a chain-shift automorphism of the actual chain is not
  available), all-`N` coherence, `H`-monodromy/germ comparison with the pinned tempered model,
  canonical eta, the single `JointNativeAt` consumed by `GateCDJointEndpoint`.
* Gates B3/B4, C/D unchanged; E/F separate and open.

## 5. Minimal resume
From `verification/source-faithful-restart`, with caches present:
`python3 workers/hull-quotient/check_gate_a_formal.py GateAOriginalCuspRootCover`.
Without caches: (1) one targeted `lake build` of the `Iut.*`/package modules imported by the Gate-A
closure (list them with `python3 ../../scripts/gate_a_closure.py`), (2)
`python3 workers/hull-quotient/build_inversion_chain_vendor.py`, (3)
`python3 local-continuation-20261020/check.py --historical-deps ActualNativeTateBase`, (4) the
checker command above. Next proof step: the second action on `R` (needs a chain-shift
automorphism of the actual chain or an equivalent source theorem) and the identification of the
candidate line/section with EtTh's `L_N`/`s1`.
