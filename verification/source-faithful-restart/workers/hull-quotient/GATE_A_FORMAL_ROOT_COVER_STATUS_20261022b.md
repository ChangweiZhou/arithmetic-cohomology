# Gate A: formal root cover over the Tate annulus chain (status, 2026-10-22b)

Gate A is **not finished**. This note records what was added in this session and what is still missing.
No `sorry`, no new `axiom`, no `@[implemented_by]`. Every audited declaration depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## New modules (this directory)

1. `GateACuspRootFormalChart.lean`
   - If an algebra is finite free over an adically complete ring, it is adically complete. No Noetherian
     hypothesis is needed (`rootAlg_isAdicComplete`).
   - The root algebra `A[t]/(t^N-θ)` is an adic ring. This gives the formal root chart `Spf R → Spf A`.
   - Formal base lifts with their functoriality (`formalBaseLift_comp`, `_id`, `isIso_formalBaseLift`),
     and the `μ_N` formal action (`formalAction_one`, `_mul`, `_over`).
2. `GateACuspRootFormalBasicOpen.lean`
   - `rootAwayEquiv`: localisation commutes with the root construction.
   - `isOpenImmersion_rootChartAway`: over a basic open, the root chart is an open immersion.
3. `GateANodeRootFormalOverlap.lean`
   - Root charts on the annulus overlap are open immersions.
   - They lie over the chain overlap charts `annulusOverlapChart` / `annulusOverlapChartY`.
4. `GateARootChainGlue.lean`
   - `RootChainData` packages node coefficients `θ_i`, an adic overlap transition `τ` with inverse,
     unit multipliers `v_i`, and the law `τ(θ_{i+1}) = v_i^N θ_i`.
   - From this data it builds the glued formal scheme `rootChainCover`.
5. `GateARootChainActualTransition.lean`
   - `τ` is fixed to be the chain's own inversion transition (`chainTransitionEquiv`).
   - It is adic in both directions.
   - `chainTransitionSpf_eq`: its `Spf` equals the vendored chain transition
     `annulusChartTransitionInvSpf`.
   - `actualRootChainCover`: the glued root cover over the actual transition.
   - `tFwd_over`: each root transition lies over the chain transition.
   - `constRootChainData`: the data can be satisfied with constant coefficients. This is a sanity
     instance, not the cusp section.

## How it was compiled

The vendored `FormalSchemes` modules needed here were compiled from `vendor/inversion-chain` into
a separate output directory. The new modules were then compiled with `lean` directly against that
directory, and `#print axioms` was run on the main declarations.

The provided `check_gate_a_formal.py` checker **could not be run**, because the vendor build
artifacts it expects at its fixed locations are absent. For that reason no `gate-a-formal-checks.json`
records were produced in this session. The five new modules have been added to its `OWN` list.

## Remaining blockers for Gate A

- **Coefficient law for the actual cusp coefficients.** It is not yet proved that the signed cusp
  coefficients (`GateANodeCuspRoot.nodeCoeff`, stated in the restricted-Laurent-series presentation)
  satisfy the law over `chainτ`. Once proved, it would produce an `ActualRootChainData` whose cover
  is the cusp root cover.
- **Structure morphism.** There is no global morphism `rootChainCover → tateChainInv` assembled from the
  chart-wise `tFwd_over` squares.
- **Identification with the source's objects.** Nothing identifies the cover with the source's
  `R_N` / `Y_N` / `s1`. The second theta/Kummer action, coherence over all `N`, `H`-monodromy and a
  canonical `JointNativeAt` are also all missing.
- Gates B3/B4, C and D are unchanged. **Corollary 3.12 and abc are untouched and NOT proved.**
