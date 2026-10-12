# DRR CP2: mixed local-unit and branch-exchange naturality

**Repository:** ChangweiZhou/arithmetic-cohomology
**Branch:** codex/drr-branch
**Status:** mathematical local calculation and **uncompiled Lean source candidate** (2026-10-11).

## Original geometric maps, no new assumed comparison

Let R be any commutative base ring, t∈R, e∈ℕ and u∈Rˣ. Define

    A_new = R[x',y']/(x'y'-(ut)^e),
    A_old = R[x,y]/(xy-t^e),
    s = u^e.

The earlier NodeChartUnit.unitChartNodeAlgHom is the **original
coordinate morphism** F_x:A_new→A_old sending x'↦sx, y'↦y.
NodeBranchSwap.nodeSwap is the actual involution σ on each of these
original nodal rings. This iteration constructs F_y by *literal
conjugation* of these two maps:

    F_y = σ_old ∘ F_x ∘ σ_new : A_new → A_old.

The new theorems unitY_x, unitY_y compute its geometric coordinates:

    F_y(x') = x,     F_y(y') = sy.

In particular unitY_intertwines proves the strict mixed diamond on
**all original nodal ring elements**:

    σ_old ∘ F_x = F_y ∘ σ_new.

This is not merely equality of generic fibres, Picard classes, or a
new diagram asserted as a hypothesis.

## Intrinsic conormal tensor and actual dualizing comparison

NodeIntrinsicAdjunctionDual.intrinsicTensorSwap is the prior genuine
conormal/Alt2 tensor involution S_T whose normalized tensor-frame scalar
is −σ. NodeIntrinsicUnitAdjunction.tensorUnit is the prior genuine
F_x-induced tensor map, with tensor-frame scalar F_x, derived from
conormal factor s and alternating factor s⁻¹.

The new tensorUnitY is the **actual composite**

    S_T,old ∘ tensorUnit ∘ S_T,new.

tensorUnitY_intertwines establishes the mixed tensor square, and
tensorUnitY_frame computes its scalar as F_y: the two branch-swap
minus signs cancel.

The full original dualizing comparison is also derived from the
existing geometric maps, rather than chosen independently:

    omegaUnitY = omegaSwap_old ∘ omegaFramePullback_x ∘ omegaSwap_new.

branchSwap_dual_evaluation and the earlier intrinsic-unit evaluation
identity then prove the crucial **full-dual evaluation** relation
for every original dualizing section φ and every original tensor z:

    omegaUnitY(φ) (tensorUnitY(z)) = F_y(φ(z)).

This is the strongest and most useful endpoint of this iteration: it
relates the mixed local automorphism on K⊗Alt2(E) to the original
Hom_A(K⊗Alt2(E),A), with no ad hoc scalar. Finally, the source
constructs kaehlerUnitY by conjugation and derives
nodeCanonicalMap_unitY_naturality, the compatibility square for the
**original** Kähler-to-dualizing map.

## Precisely remaining obligations

1. **Compilation:** this and upstream CP2 files lack a Lean kernel
   receipt; the current runtime has no Lean, Lake or Mathlib cache.
   No GitHub Actions runs were started because of the usage budget.
2. **Full local transition group:** two successive arbitrary unit
   rescalings and their group law should be checked intrinsically.
   Conjugation covers the y-rescaling case, but arbitrary nodal étale
   overlaps are more general than x/y unit scalings and branch exchange.
3. **Original global scheme:** reconstruct the real cotangent-complex
   correction on an arbitrary arithmetic surface from local nodal
   charts and prove global determinant and canonical section gluing.
4. **Mumford/Deligne:** construct the canonical generic Mumford map,
   prove its local orders and normalization, and finally the actual
   Quillen/Deligne/Faltings metric and arithmetic-degree comparison.

No new MumfordIso, abstract equality-as-data, axioms, sorry or
admit are introduced. Do not mistake uncompiled source for completed
formalization or replace missing geometric producers with assumptions.

## Independent exact checks

The companion test validates actual ring coordinate substitutions,
Kähler coefficient covariance, opposite determinant characters,
conjugation of ring maps, and cancellation of the two branch-exchange
signs in 15,000 randomized exact rational instances and 2,016 modular
cases. These are mathematical sanity checks, **not** Lean proofs.

Focused verification on a compatible checkout:

    lake build RequestProject.Mumford.NodeMixedUnitSwap
    lake env lean RequestProject/Mumford/NodeMixedUnitSwapAudit.lean
    python3 tests/drr_node_mixed_unit_swap_regression.py
