# Gate A — progress on the four fixed obligations (status, 2026-10-23b)

**Gate A is NOT closed.** No `JointNativeAt h27 D htwo w hw z` has been constructed. The closing
contract (`GATE_A_CONTRACT.txt`) is unchanged. The original `h27, D, w`, root `z`, single
E/tau/common zero and original q pilot are unchanged too. No `sorry`, `admit`, new axiom, replacement
model or assumed target field was introduced. Every module listed below was checked on its own in
the isolated pinned context and depends only on the axioms `propext, Classical.choice, Quot.sound`.

Check scope: the build directory had no compiled artifacts, so the prerequisite import closure of
these modules was recompiled from source first. That covers the vendored formal-scheme library,
the `GateALevel*` modules, the original cusp-root-cover modules and the actual original Tate chain
(402 modules in total), and all of them compiled. After that, each new module was checked
individually against that closure. The full default build was not rerun.

Closing theorem being targeted (unchanged consumer):
`ActualOriginalThetaJointNativeValues.native_joint_branch_family` with premises
`E : CompatibleCoverEtaSystem h27 D w A C H`, `tau`, `htau`, `S0 gamma0 P0`, `S gamma P`, and
`hJoint : ∀ i, HasNativeThetaEvaluationAt … (P i) S0 gamma0 P0 E tau htau`.

## Obligation 1 — actual constants `O_{K_N}`, `K_N = K(μ_N, q^{1/N})`

Feeds the coefficient side of premise `E`: the `μ_N` coefficients and the Galois action on the
q-roots. It also supplies the level/base-change maps of the covers used for `P`.

| Module | Result |
|---|---|
| `GateASourceConstants` | ONE coherent root chain `rootSeq` in one algebraically closed `Ω`, giving `qroot p m N` with `qroot_pow`, `qroot_compat`, `qroot_at` (level `m` is the original root `p`) and `qroot_one`. `Kfield` is `K(μ_N(Ω), q_N)` (the WHOLE group `μ_N(Ω)`, so no primitive root is chosen) and is finite-dimensional. `Oring` is the integral closure (Noetherian). Also proved: the transition maps `levelHom`, `levelHom_qElt`, `oneEquiv : A ≃+* O_{K_1}` with `oneEquiv_q`, surjectivity of `rootUnitDown`, and adic completeness `Oring_isAdicComplete`. |
| `GateASourceConstTower` | `srcTower : ConstTower` on these constants. `srcLevelOneIso` identifies level 1 with the original cusp root chain over `(A,I,q₀)`. `srcLevelRootBaseChange` gives level `m` over the original root `p`. Specialized to the ACTUAL data (`Integers D w`, `completionAt`, `AlgebraicClosure`, maximal ideal, `parameter`, `m = 2ℓ`) as `actualTower`, with `actualTower_q_twoEll`, `actualTower_q_one`, `actualLevelOneIso`, `actualLevelTwoEllBaseChange`, `actualTower_isAdicComplete`, `actualTower_integral`, `actualLevelTwoEll_toSourceSpace` (into the original `sourceSpace = rootChain`), `actualLevelOne_toOriginalChain` and `actualTowerMap_refl/trans`. |

Remaining under obligation 1: identify the coherent `μ_N(Ω)` and q-root system with the retained
standard cyclotomic marking (`galoisMu` / `Mu h27 D w N`) inside `PadicAlgCl`. That means a
comparison `AlgebraicClosure (completionAt …) ≃ PadicAlgCl …` respecting the original q-root
choices. This has not been done yet.

## Obligation 2 — the full second action on the glued tower and its action difference

Targets premise `E`.

| Module | Result |
|---|---|
| `GateAGluedShift` | The chain-shift lift `t_{i+1} ↦ u t_i`, GLUED on the formal root cover (`globalShift`). It lies over the index shift of the ORIGINAL inversion chain (`globalShift_over`) and commutes with the `μ_N` action (`globalShift_action`). Changing `u` to `uζ` changes the lift exactly by the action of `ζ` (`globalShift_choice`). Actual cusp version: `cuspGlobalShift` (requires `u^N = -1`). |
| `GateANodeDeck` (new) | The deck map `x ↦ ζx`, `y ↦ ζ⁻¹y` on the ACTUAL completed node (`nodeDeckMap`), together with `T ↦ ζT` on the actual overlap (`overlapDeckMap`). It commutes with BOTH actual restrictions: the forward one and the backward one through the original inversion gluing (`overlapDeck_comp_forward/backward`). The level-`N` cusp theta element and the signed coefficients are EXACTLY deck-invariant (`nodeDeckMap_nodeCuspTheta`, `nodeDeckMap_nodeCoeff`). |
| `GateARootDeck` (new) | Deck maps on the completed overlap rings (`axDeck`, `ayDeck`), with squares for `jx`, `jy` and the ACTUAL chain transition `chainτ`. The actual root multiplier satisfies `axDeck(Φ⁻¹T⁻¹) = ζ⁻¹·Φ⁻¹T⁻¹` (`axDeck_cuspMult`). Gluing gives `deckMap` (`t_i ↦ c_i t_i`) for any deck-compatible root-chain data. For the actual cusp root cover this is `cuspDeckMap` with `c_i = ζ^{-i}`, and all hypotheses are proved (`cuspDeckData`). |
| `GateAFullAction` (new) | Laws of the full glued action. `deckMap_action`: the deck lift commutes with the `μ_N` action. `deckMap_shift`: the theta-group commutator `deck_ζ ≫ shift_u = shift_u ≫ deck_ζ ≫ action(ζ)`. Actual cusp versions: `cuspDeckMap_action` and `cuspDeckMap_shift`. The `μ_N`-valued discrepancy between the deck lift and the shift lift is forced by the actual transition `t_i = T·t_{i+1}`. It is not chosen. |

Remaining under obligation 2:
- The group laws `deck_{ζ₁} ≫ deck_{ζ₂} = deck_{ζ₁ζ₂}` and the level-map compatibility of
  `deckMap` (the latter follows the pattern of `GateALevelActionCompat`).
- Packaging these as ONE `CompatibleCoverEtaSystem`. That structure is indexed by the original
  subgroup `H ≤ PiY h27 D w C` of the ORIGINAL tempered group. A cocycle on `H` can only be read
  off once `H` acts on these covers, which is obligation 3. So `E` is NOT yet constructed.

## Obligation 3 — formal → analytic → tempered comparison on the same covers

Targets premises `P0`, `P` (`NativeCoverPointLift`) and the `H`-action needed for `E`.

Inspection result: `PiX h27 D w` is `temperedGroup` of the original localized curve, and
`PiEtale` is a quotient of the Galois group of the function-field closure
`Genuine.Ω (localCurve h27 D w).E`. The existing comparison API is `tempToEtale` together with the
arithmetic projection. No existing API maps the formal root covers built above, or their
automorphisms, to `PiX` or `PiEtale`. The precise missing statement, isolated and not assumed, is:

> For each positive `N`, there is an action of the original `PiY h27 D w C` (and of `H`) on the
> actual level-`N` formal root cover `cuspRootChainCover` over `O_{K_N}`, compatible with the
> constants action of obligation 1 and with the level maps. Under the independent
> fundamental-group comparison, the geometric part of this action is generated by
> `cuspDeckMap`, `cuspGlobalShift` and `cuspGlobalAction`. The original marked point and
> constant-cover squares commute for the same arithmetic projection `A`.

Proving this requires algebraizing the formal covers (Grothendieck existence over the complete
DVR), passing to their generic fibre as finite étale covers of the original curve, and then
identifying them with tempered covers. None of this is formalized in the project or in the pinned
Mathlib. The independent fundamental-group comparison boundary is unchanged.

## Obligation 4 — Hensel/root-germ ⇒ `hJoint` ⇒ `JointNativeAt`

Targets premise `hJoint` and then the closing package. Not started in this session: it consumes
the concrete source-marked `E`, `P0` and `P` from obligations 2 and 3, which do not exist yet.

## Summary

| Obligation | Closing premise | State |
|---|---|---|
| 1 | coefficients of `E`; level/base-change for `P` | actual constants tower built and specialized; identification with the standard cyclotomic marking still open |
| 2 | `E` | full geometric generator set (μ_N action, deck, shift) glued on the actual cover, with commutation and commutator laws proved; cocycle packaging blocked on obligation 3 |
| 3 | `P0`, `P`, `H`-action | missing comparison statement isolated (above); not constructed |
| 4 | `hJoint`, `JointNativeAt` | not started (depends on 2 and 3) |
