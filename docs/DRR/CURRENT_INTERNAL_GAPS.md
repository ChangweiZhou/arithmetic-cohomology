# DRR: current mathematical and validation gaps

As of 2026-10-14 19:45 UTC. Branch: `codex/drr-branch`.
Verified remote proof/publication baseline: [`e64c3c7b09d64df86584681ad333298fcea4b877`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/e64c3c7b09d64df86584681ad333298fcea4b877).

This is the authoritative current gap list. It supersedes stale “current”, “next”, and publication-hold statements in earlier dated notes. The [previous complete register and iteration history](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/docs/DRR/CURRENT_INTERNAL_GAPS.md) remain preserved at the pinned revision. Closed work is listed separately from open obligations below.

“Checked and published” means the named exact sources have focused successful checks and are present at the baseline. It does not certify every import facade, historical source candidate, or the whole branch. “Authored/unvalidated” is distinct from a missing mathematical construction. This refresh changes documentation only and performs no Lean, setup, cache, or CI work.

## Checked and published; remove from the open queue

- The original raw double-Cartier cokernel row and supported restriction-quotient attachment, the actual abelian sequence/Ext–LES extraction, and the affine quasicoherent H1 route are checked. The original supported endpoint H1 and double-supported total H1 vanish under their actual finite-support hypotheses; no ambient line-bundle H1 vanishing is claimed. See [SupportedQuotientH1.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/RequestProject/DRR/Divisor/SupportedQuotientH1.lean) and [Ext–LES checked scope](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/docs/DRR/ORIGINAL_SUPPORTED_EXT_LES_CHECKED_2026-10-14.md).
- [OriginalDoubleSupportedH0RowCore.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/RequestProject/DRR/Divisor/OriginalDoubleSupportedH0RowCore.lean) supplies the native integral `originalDoubleSupportedH0Row`. Its `_i` and `_q` lemmas identify the literal original cohomology maps. This is checked and published, not an awaiting H1/Ext join. [Exact acceptance scope](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/docs/DRR/ORIGINAL_SUPPORTED_H1_AND_H0_ROW_CHECKED_2026-10-14.md).
- The reusable square-zero determinant and independent-target determinant-data algebra has focused checks, including [IndependentDeterminantForcedTarget.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/RequestProject/SerreLambda/IndependentDeterminantForcedTarget.lean). Its theorem compares full integral lattice maps for the stated algebraic inputs. It does not independently certify the original geometric R31/R32 attachment or supply its square-zero hypothesis.

## Current critical path: original D2 supported-row and insertion comparison

1. **Native endpoint H0 finite-projectivity: closed by focused check.** The actual original inner and outer supported H0 carriers are finite and projective over O_K, using the checked native Cartier-line H0 donor and the original closed-immersion base-linear equivalence. The inner line is the literal twistDown of the original line by the other divisor. No ambient curve H0/H1 finiteness or vanishing is assumed. See `OriginalSupportedH0FiniteCore.lean` and ordinary `OriginalSupportedH0FiniteAudit.lean` (seven declarations, standard axioms only). The next attachment is finite/projective total H0 and the existing determinant EF/FE receiver, not a reproof of endpoint finiteness.
2. **Integral determinant data and common-Cech normalization.** Attach those actual native H0 modules, literal supported maps and independent target determinant data to the original Cech/S6 finite models, including rank casts, bases and actual model-change homotopies. Do not assert projectivity of raw Cech terms or identify independently chosen bases by fiat.
3. **Both compatible finite filtrations.** Construct/validate the E/F and F/E supported `rowDeterminantMap` transport triangles for the same total quotient; retain genuine nonacyclic S6 degree-one blocks, integral H1 and torsion. The original geometric strict/forced comparison and the determinant-one shear attachment must be established on those actual objects; the checked algebraic donor alone does not do this.
4. **Original insertion-order equality.** Compute the actual graded quotient-factor Koszul permutation and combine it with the original source/cokernel order swaps, both per-order normalizations and model comparisons. Prove equality of the two preexisting `arithmeticTwoStageInsertion` maps. Equality after a possibly nonsurjective ambient H0 map cannot be canceled. No blanket H1 vanishing or arbitrary scalar normalization is allowed.
5. **Global integral CUBE/VAR.** Complete the original moving/vertical-support construction and presentation, embedding and geometric base-change independence below.

## Other unresolved original-target obligations

- **D1:** universal original horizontal two-effective-finite-flat-Cartier moving/presentation for every line, or a genuine integral vertical supported derived CUBE preserving H0/H1 and torsion.
- **D3:** actual global dualizing H0, geometric Serre residue/cup trace, H0 GAGA and original S4/S6 integral determinant-lattice comparisons. Existing general donors and focused original subresults do not certify this whole attachment.
- **D4:** original cohomological Quillen determinant norm and Bott–Chern anomaly on the same objects.
- **D5:** same-map Faltings/Deligne/Jorgenson/Wentworth comparisons with exact 2π factors, signs, orientation, zero modes and metric conventions.
- **D6:** fixed-original-map numerical arithmetic Noether identity. Do not use the known invalid universal isometry-to-degree bridge or infer it from a Picard-class equality.

## Authored-but-unvalidated and operational/publication boundaries

The older R19–R32 geometric tower, quotient, homotopy, shear and two-order comparison sources remain candidates except for exact submodules covered by the newer focused acceptances. Do not carry their old blanket “uncompiled” language onto the checked narrow cores; equally, do not extend those narrow checks to the entire geometric closure.

D7 remains targeted validation of every still-unvalidated receiver/facade and eventual aggregate import/branch CI integration. No full-branch build is claimed. The completed D publication backlog through the supported H1/native H0 row is remote at the baseline. The native Mumford finite-H0 donor and its required checked narrow predecessors are now reused in the endpoint proof; their original acceptance evidence is preserved. The next publication action for a new proof packet requires its own source-specific validation; documentation publication does not supply it.
