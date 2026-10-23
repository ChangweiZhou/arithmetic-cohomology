# Gate A: cusp root cover over the actual inversion chain (status, 2026-10-22c)

Gate A is **not finished**. Corollary 3.12 and abc are **not** proved. This note records what
this session added and the precise obligations that remain. No `sorry`, `admit`, new `axiom` or
`@[implemented_by]`. Every audited declaration uses only `propext`, `Classical.choice`, `Quot.sound`.

## Milestone 1: actual signed cusp coefficients over the actual transition — DONE

`GateANodeCuspCoeff.lean` (split out of `GateANodeCuspRoot.lean`, same namespace and names, proofs
copied unchanged). `GateANodeCuspRoot` now imports it. The split was needed so the coefficient law
can be used without pulling in the number-field stack that only the `Original` section needs.

`GateARootChainCuspCoeff.lean` (namespace `Iut.SourceFaithful.GateARootChainCuspCoeff`):
- `chartEquiv_jx`: `Φ ∘ jx = overlapQuotHom`, where `Φ = annulusOverlapChartRingEquiv : A{1/x} ≃ R{T,T⁻¹}`.
- `chartEquiv_chainτ_jy`, `chartEquiv_comp_chainτ_comp_jy`: `Φ ∘ chainτ ∘ jy = backwardMap`.
  So the exact inversion transition `chainTransitionEquiv`, read in the Laurent chart, **is** the
  original inversion pullback `backwardMap`. The proof goes through `chainTransitionEquiv_toRingHom`
  and the completion transports. Nothing is assumed.
- `cuspCoeff_law`: `chainτ(jy θ_{i+1}) = v^N · jx θ_i` with `θ_i = nodeCoeff i = (-1)^i·nodeCuspTheta`
  and `v = Φ⁻¹(T⁻¹)` (`cuspMult`, `chartEquiv_cuspMult`). It is derived from
  `GateANodeCuspRoot.nodeCoeff_transition`.
  - Orientation: `θ_i = T^N θ_{i+1}` on the overlap, so `τ(θ_{i+1}) = (T⁻¹)^N θ_i`.
  - The root transition sends `t_{i+1} ↦ T⁻¹ t_i`, i.e. `t_i = T t_{i+1}`. This matches
    `GateANodeCuspRoot.node_root_relation`.
- `cuspRootChainData : ActualRootChainData` with `θ := nodeCoeff`, `v := cuspMultFun` (constant
  `Φ⁻¹(T⁻¹)`), and `coeff := cuspCoeff_law`. No field is assumed.
- `cuspRootChainCover`: the glued formal root cover of the actual cusp coefficients, built over the
  actual chain transition.
- `cusp_tFwd_over`: its transitions lie over `annulusChartTransitionInvSpf`.

## Milestone 2: global structure morphism to the original `tateChainInv` — DONE

`GateARootChainToChain.lean`:
- `RootChainDataGlue.glue_compat`, `glue`, `ι_glue`: gluing criterion for morphisms out of any root
  cover. Only the forward overlap squares carry content: far overlaps are empty, and backward
  squares follow by inverting `tFwd`.
- `tateInv_chart_glue`: the original chain's glue relation
  `annulusOverlapChart ≫ ι_i = transition ≫ annulusOverlapChartY ≫ ι_{i+1}`, extracted from
  `tateChainInvGlueData'`.
- `chartProj_forward`: the overlap squares of the chart projections `structMap_i ≫ ι_i`. They come
  from `overlapRootChartX_over`, `overlapRootChartY_over`, `tFwd_over` (which rests on
  `chainTransitionSpf_eq`) and `tateInv_chart_glue`.
- `ActualRootChainData.toTateChainInv`: the global morphism `rootChainCover ⟶ tateChainInv`.
  - `ι_toTateChainInv`: on each patch it is the canonical chart projection.
  - `toTateChainInv_unique`: it is the only morphism with that property.
- `cuspRootChainToChain`, `ι_cuspRootChainToChain`: the cusp specialization.

## Additional: glued global `μ_N` action — DONE

`GateARootChainAction.lean`:
- `rootChain_glue_rel`: the root cover's own glue relation.
- `fX_equivariant`, `fY_equivariant`, `tFwd_equivariant`: the overlap maps are equivariant. The last
  one uses that the actual chain transition fixes `R`.
- `globalAction`, with `ι_globalAction`: for `ζ ∈ R`, `ζ^N = 1`, the patch actions `t ↦ ζt` glue.
- `globalAction_over`: the action lies over `tateChainInv`.
- `globalAction_one`, `globalAction_mul`: it is a group action.
- `cuspGlobalAction`, `cuspGlobalAction_over`: the cusp specialization.

This is the geometric cover action. It is **not** the second theta/Kummer action of the source.

## How it was checked

I used targeted direct `lean` compilation against the pinned toolchain and Mathlib. The vendored
corrected inversion-chain sources were compiled into a separate output tree
(`_scoped_build/`, git-ignored), building only the import closure actually needed. The helper is
`scoped_closure.py`.

- **Checked, with no errors or warnings:** `GateANodeCuspCoeff`, `GateARootChainCuspCoeff`,
  `GateARootChainToChain`, `GateARootChainAction`.
- **Also rebuilt as imports:** the existing `GateARootChainActualTransition`, `GateARootChainGlue`,
  `GateANodeRootFormalOverlap`, `GateACuspRootFormal*`, `GateANodeCuspTheta`, `GateACuspThetaLimit`,
  `GateANodePolynomial*`, `GateAFormalDivisorChartMaps`, `GateACompletionTransport`, and the
  vendored `FormalSchemes` modules they import, including `TateChainInvGlue` and `GlueMorphisms`.
- **Refactored `GateANodeCuspRoot`:**
  - Its generic part (everything except the `Original` section) was recompiled as a stripped
    copy. `GateANodeCuspRootShift` was recompiled against that copy. Both compiled with no errors.
  - The unchanged `Original` section was **not** recompiled. It needs the
    `ActualNativeTateBase → Iut/...` closure, which has no build artifacts in this environment
    and was not rebuilt.
- **Not run:** the optional `check_gate_a_formal.py` preflight. The new modules were added to its
  `OWN` list.

## What remains for Gate A (each an explicit open source comparison)

1. **EtTh `R_N`/`Y_N`/`L_N`/`s1` identification.**
   - Not done. Nothing identifies `cuspRootChainCover` with EtTh's `Ÿ_N`/`R_N`, or the cusp
     coefficients with the source section `s1` of `L_N`.
   - Comparing the formal model to the pinned tempered-fundamental-group objects (`PiY`, `H`, `C`
     in `ActualEtThJointSourceInterface`) needs a fundamental-group comparison for the glued formal
     scheme. No such comparison exists in the project.
2. **All-`N` coherence.**
   - The current coefficient `nodeCuspTheta (M := N)` has `N` cusps per component. It is **not** a
     power of the `M = 1` coefficient, so no transition `R_{Nk} → R_N` (`t_{Nk}^k ↦ t_N`) follows
     from the present data.
   - Precise missing statement: for `N ∣ M`, units `w_i` with
     `θ^{(M)}_i = w_i^{M}·(θ^{(N)}_i)^{M/N}` compatible with `cuspMult`; or a reformulation with one
     fixed section for all `N`, as in EtTh.
   - This is a source-faithfulness question about which section is rooted. It must be settled
     against EtTh before coherence can be proved.
3. **Second (theta/Kummer) action, `H`-monodromy, canonical `JointNativeAt`.** Unchanged and open.
   The `μ_N` action above is only the geometric cover action.
