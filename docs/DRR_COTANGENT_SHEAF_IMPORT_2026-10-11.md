# DRR CP6: reuse of original Kähler-sheaf cotangent frames

Date: 2026-10-11. Branch: `codex/drr-branch`.

## Exact source provenance and status

- Source: `main@bfffb76655dad92daef8c6facff1809e00f7b209`.
- Starting DRR head: `15853602d22c6b79d223a90245b0d12165c7969c`.
- Selective integration: 20 absent transitive Lean source modules, original `Verification/CotangentSheafFramesAudit.lean`, original source-bound local receipt and original axiom log. All source files are linked by their **original Git blob SHA**, rather than rewritten.
- The 20-module dependency closure has been checked: each imported `RequestProject` file is either among these 20 or already on the retained DRR branch with an **identical blob SHA** to `main`.
- The original main receipt `docs/Integration/ACTUAL_COTANGENT_SHEAF_FRAMES_2026-10-11.json` reports local Lean 4.28.0 exit code 0 for the cotangent sheaf consumer and axiom audit. Its printed axioms are precisely `propext`, `Classical.choice`, and `Quot.sound`.
- No *new* DRR-branch Lean build was executed; the port is an exact-source transfer of previously checked source into the matching dependency environment. Do not claim a branch-specific compiler receipt.

## Genuine geometric inputs made available

- `complexFibreCotangentCoordinateSection`: the **actual** Kähler-module sheaf section `d(coordinate)` on the original complex fibre, using original affine restriction, not a formal differential symbol.
- `complexFibreCotangentCoordinateSection_restrict`: naturality on the same actual open site.
- `affineKaehlerBasis_isFrameOn`: the rank-one module basis produces an actual sheaf frame, including every affine subopen.
- `complexFibreGlobalTransition_exists_cotangentSheafFrames`: on the actual global-chart overlap, the **evaluated** change-of-Kähler-sheaf-frame coefficient of the original coordinate differentials is exactly `deriv T_{pq} z`.

## Immediate focused next theorem

Restrict the global-chart overlap to original `ComplexFibreLineFrameChartIndex` for `L`. Their partial-homeomorphism functions agree with the global charts definitionally. Reuse the imported Kähler-sheaf-frame theorem at `i.center`, `j.center`, then multiply the evaluated frame coefficient by the **actual inverse line-frame multiplier**. The target is the previously constructed `complexFibreSerreDualTransition C σ hSmooth L i j z`, not an arbitrary isomorphic line.

Do not claim yet that the complex-analytic coefficient carrier is the **analytification of the integral** `omegaAdj ⊗ L⁻¹`: the latter requires a conormal/ambient-adjunction comparison. Likewise algebraic cup/residue trace normalization, H0 GAGA, determinant-line scalar extension and Quillen norm comparison remain open.

## Verification commands

    lake build --no-cache Verification.CotangentSheafFramesAudit
    lake env lean Verification/CotangentSheafFramesAudit.lean

Retain the exact scope of the original receipt. Do not launch expensive hosted CI on this source-only integration without a usable Actions budget.