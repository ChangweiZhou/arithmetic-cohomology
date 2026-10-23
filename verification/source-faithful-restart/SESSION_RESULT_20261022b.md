# Session result 2026-10-22 (b) — Gate A3 cusp-section steps

Stage 1 is **NOT complete**. Gates A, B, C, D all remain OPEN at their closing theorems.
This session closed the specific Gate A3 sub-steps listed below. Nothing here proves
Cor. 3.12, E1/E2, the F transfer, or ABC.

## Environment rebuild (no new dependency sources)
* The non-Mathlib library modules needed by the Gate A closure were built with one targeted
  `lake build <module list>` (265 explicit library/root modules; no default/full build).
* The 59-module isolated inversion-chain vendor closure was rebuilt with
  `workers/hull-quotient/build_inversion_chain_vendor.py`; all 59 `.olean` SHA-256 values equal
  the historical records (checked against the previous `inversion-chain-build-state.json`).
* Ordinary worker prerequisite: `python3 local-continuation-20261020/check.py --historical-deps ActualNativeTateBase`.

## New modules (all in `workers/hull-quotient/`, isolated Gate-A checker, all PASS,
## no `sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`)

| Module | Main results |
|---|---|
| `GateACuspThetaLimit.lean` (Mathlib only) | `thetaCorrection` (unique adic limit of `∏_{k≥1}(1-ρ^{kM}x^M)(1-ρ^{kM}y^M)`), `thetaCorrection_isUnit`, `cuspTheta_transition`: `f θ = -t^M · g θ` exactly |
| `GateANodeCuspTheta.lean` | the above on the ACTUAL completed node `annulusAlgebra R I q` and overlap `RestrictedLaurentSeries R I` with `overlapQuotHom` / original-inversion `backwardMap`: `nodeCuspTheta_transition`, `nodePolynomial_truncatedCusp_tendsto` |
| `GateACuspThetaFullRestriction.lean` | forward/backward sheaf restriction for ARBITRARY completed node elements (`gen_forward_full`, `gen_backward_full`), generic `gen_cusp_compat` |
| `GateACuspThetaSectionCompat.lean` | ORIGINAL chain: `cuspTheta_overlap_compat`, `cuspTheta_intersection_compat` (`res θ_i = (-T^M)·res θ_{i+1}`) |
| `GateAOriginalCuspThetaSection.lean` | cusp cocycle (`cuspUnits_eq : -T^M = -(T)^M`), `cuspLine`, proved all-pair compatibility, `globalCuspThetaSection`, `cuspThetaSection : O ⟶ cuspLine` |
| `GateAOriginalCuspThetaLimit.lean` | the literal `GateACuspLocalEquation.truncatedCusp` converge to the element (`truncatedCusp_tendsto`); on each node the section is the literal cusp-equation section times a UNIT (`nodeSectionFull_cuspThetaElement`) |
| `GateACuspThetaPowerLine.lean` | sign is a coboundary on the chain: `powerCocycle_eq_pow : powerCocycle M = linearCocycle ^ M`, `linePowerSuccIso`, `globalSignedCuspSection`, `signedCuspSection : O ⟶ L^{⊗M}` (`L = degreeOneLine`) |
| `GateACuspRootAlgebra.lean` (Mathlib only) | local root algebras `A[t]/(t^N-θ)` (no unit assumption), forward/backward restrictions, `rootTransition` ring iso, cover action `t ↦ ζt` and equivariance |
| `GateANodeCuspRoot.lean` | the above on the actual nodes for `θ_i = (-1)^i·nodeCuspTheta`: `nodeCoeff_transition`, `node_root_relation` (`t_i = T·t_{i+1}`), `nodeRootTransition`, `node_forward_action`, `node_backward_action`, original specialization |

Records: `workers/hull-quotient/gate-a-formal-checks.json`; logs `workers/hull-quotient/gate-a-formal-logs/`.
Command (from `verification/source-faithful-restart`):
```
python3 workers/hull-quotient/check_gate_a_formal.py <Module>
```
Historical dependency artifacts were rebuilt/reused where hash records matched; this is not a
fresh certification of every historical dependency context.

## What is now closed in Gate A3
On the SAME actual inversion-glued formal root chain (original integer base, original prescribed
root parameter `r`), a cusp-type theta section is CONSTRUCTED (not assumed) as a global section
of `L^{⊗M}`, `L = degreeOneLine`, whose local equation on every node is the literal cusp
equation `(x^M-1)(y^M-1)` times a unit. The local `N`-th root algebras of this section
(`M = N`), their overlap gluing `t_i = T·t_{i+1}`, and the `μ_N` cover action with
equivariance are constructed at ring level on the actual completed node/overlap rings.

## Remaining open (exact)
* Identification of `degreeOneLine`/root chain/cusps with EtTh's `L_N`, `Y_N` and its cusps, and
  of `signedCuspSection` (with `M = N`) with EtTh's `s1`. This needs the comparison of the root
  chain with the original tempered/log curve and the cusp normalization `x^N = 1`.
* The glued formal scheme `R_N` (relative Spec of the root algebras over the chain), the SECOND
  (theta/Kummer) action on the same `R_N`, all-`N` transition coherence, the `H`-monodromy/germ
  comparison with the pinned tempered model, canonical eta, and the single canonical
  `JointNativeAt` consumed by `GateCDJointEndpoint`.
* Gates B3/B4 and C/D as in `SESSION_RESULT_20261022.md` (unchanged this session).
