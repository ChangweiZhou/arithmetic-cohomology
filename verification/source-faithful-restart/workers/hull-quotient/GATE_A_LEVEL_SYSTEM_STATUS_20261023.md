# Gate A — level system of cusp root covers (status, 2026-10-23)

**Gate A is NOT closed.** No `JointNativeAt h27 D htwo w hw z` has been constructed.
The closure contract (`GATE_A_CONTRACT.txt`) is unchanged, and so are the original `h27, D, w`,
root `z`, the single E/tau/common zero, and the original q pilot. No `sorry`, `admit`, new axiom or
assumed target field was added. Every new module listed below checks with axioms
`propext, Classical.choice, Quot.sound` only.

## 1. Resolving the source-binding obstacle (EtTh, definitions before Prop. 1.1)

In EtTh, `Y_N` lives over `O_{K_N}` with `K_N = K(ζ_N, q^{1/N})`. Its special fibre is a chain of
`P^1`'s, and the map `Y_M → Y_N` (`N | M`, `k = M/N`) is the `k`-th power map on each component.
There is one cusp section `s1` on `Y_1`, and `L_N^{⊗N} ≅ L_1|_{Y_N}`.

The previous "obstacle" was a mis-posed comparison: it asked for a raw polynomial power identity
in a single unchanged ring. The correct comparison works as follows:

* The level-`N` node is `A_N = R_N{x,y}/(xy − q_N)`, where `q_N^N = q`.
* The comparison `A_N → A_M` is `x ↦ x^k`, `y ↦ y^k`, `q_N ↦ q_M^k`, with constants mapped through
  `R_N → R_M`. On the overlap `R{T,T⁻¹}` it is `T ↦ T^k`.
* Under these maps the level-`N` cusp theta element pulls back **exactly, with no unit**, to the
  level-`kN` element (`nodeLevelMap_nodeCuspTheta`, `nodeLevelMap_nodeCoeff`).

So `nodeCoeff` at level `N` is the pull-back of the fixed `s1`, written in the trivialization of
`L_N^{⊗N}` whose transition is `T^N`. The trivialization of `L_N` has transition `T`. The root `t`
is the inverse of the trivializing coordinate. The vertical DN/tau section is not used anywhere.

## 2. What is proved (new modules in this directory)

| Module | Content |
|---|---|
| `GateALevelThetaPullback` | `cuspTheta_level`: abstract exact pull-back of the cusp theta element under power maps |
| `GateALevelNodeMap` | `nodeLevelMap`, `overlapLevelMap`; commutation with the forward restriction and with the ORIGINAL inversion backward restriction; exact coefficient comparison |
| `GateALevelRootCover` | power lift `t ↦ t^k` (`powLift`); overlap level maps `axLevel`, `ayLevel`; commuting squares with `jx`, `jy`, `chainτ`, cusp multipliers; continuity |
| `GateALevelRootChainMap` | glued morphism of formal root covers `levelMap : R_M ⟶ R_N` for root-chain data; `cuspLevelMap` for the actual cusp data |
| `GateALevelCoherence` | `levelMap_comp`, `levelMap_id` (the system is coherent, not a set of independent choices) |
| `GateALevelTower` | `ConstTower` (ℕ+-indexed constants with `q_N`), `towerCover`, `towerMap`, `towerMap_refl`, `towerMap_trans`; universal tower `R[X]/(X^n − q)` with `univTowerLevelOneIso` (level 1 ≅ cover over the original `(R,I,q)`) |
| `GateALevelActionCompat` | the level maps intertwine the geometric `μ_N` actions (`ζ'^k = φ ζ`, `nodeLevel_action`) and the chain-shift lifts `t_i ↦ v t_{i+1}`, `v^N = −1` (`v'^k = φ v`, `nodeLevel_shift`) |

**Original section recompiled.** The full import closure of `GateANodeCuspRoot` and
`GateANodeCuspRootShift` (175 modules, Original section included) was rebuilt from source in the
isolated pinned context, and every module succeeded. This supersedes the earlier limitation that
the unchanged Original section had not been recompiled, but only for this closure.

## 3. Exact remaining theorem(s) for Gate A

1. **Constants `ζ_N`.** The universal tower adjoins `q^{1/N}` but not `ζ_N`. Base change to
   `O_{K_N}` (adjoining `μ_N` compatibly in `N`) is not yet formalized, so the
   `μ_N`-compatibility in `GateALevelActionCompat` is stated for given compatible roots of unity.
2. **Second theta/Kummer action.** The chain-shift lift is the translation part only. Still
   needed: identify the full theta action on `R_N` (shift combined with the `q^{1/N}`-Kummer
   twist), construct it on the glued `towerCover` (not only on node rings), and derive the action
   difference against the geometric `μ_N` action as a coherent all-`N` system.
3. **Comparison with the original `Π_Y, H, C` and marked points.** Bind the formal/analytic/
   tempered comparison on these same covers to the original data. The independent
   fundamental-group comparison boundary stays in place.
4. **Evaluation.** Apply native root-germ/Hensel uniqueness and all-`N` specialization to obtain
   all-label evaluation (`hEval`). Then construct `JointNativeAt h27 D htwo w hw z` with no
   unproved fields.

Only after step 4 can Gate A be marked closed.
