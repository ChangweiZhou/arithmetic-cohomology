# Actual global line dbar and open descent: checked executable recovery

Checked on 2026-10-15 against Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; publication base `0ae8b91c52d5f424f9142deb8dbd6c714ff1ee7a`.

## Current focused acceptance

- Session **68437** passed unchanged `ComplexFibreGlobalLineDbar` and its unchanged original **twelve-report audit**.
- Session **28755** passed unchanged `ComplexFibreOpenLineDescent` and its unchanged original **nineteen-report audit**.
- All four stages passed ordinary **180-second / 6500-MiB / one-thread** limits. All thirty-one reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Both captures preserve clean compiler/lock/marker postchecks. No historical resource exception or whole-branch build is used.

The [four-terminal receipt](../../verification/wentworth-actual-line-dbar-open-descent-recovery-20261015/receipt.json) binds every terminal, exact source/configuration, setup/compiler log, stderr, exit, input manifest and accepted family. The [global dbar audit](../../verification/wentworth-actual-line-dbar-open-descent-recovery-20261015/global-line-dbar-audit.log) and [open-descent audit](../../verification/wentworth-actual-line-dbar-open-descent-recovery-20261015/open-line-descent-audit.log) are retained verbatim. Both producers and both audits already match the pinned remote branch byte-for-byte, so no Lean source is reuploaded. The complete 74-source closure matches that base; all 72 accepted producer families and 1008 recorded artifact facets were rehashed.

## Actual global complex-linear differential

The carrier is the existing `ComplexRationalPoint C σ` with `complexRationalPointTopology C σ`, actual frame charts and actual evaluated frame coefficients. The generic-fibre hypothesis `SmoothOfRelativeDimension 1 (genericFibreMap C)` remains explicit. The newly checked map is

`complexFibreSmoothLineZeroSubmodule C σ hSmooth L →ₗ[ℂ] complexFibreSmoothLineOneSubmodule C σ hSmooth L`.

Coefficient and form data remain defined only on genuine chart targets. Ambient representative choices are auxiliary; equality on open targets proves independence of their derivatives. The full literal overlap law follows by differentiating the actual zero-form descent equation, using previously checked holomorphicity of the actual frame coefficient and coordinate transition. Complex-linearity follows from target-local comparison and local derivative addition/scalar laws. It does not assume a linear choice of representative.

Forms take values in continuous real-linear anti-complex maps `ℂ →L[ℝ] ℂ`, with `A(a*v)=star(a)*A(v)`. The coefficient remains `(2:ℂ)⁻¹*(Df(1)+Complex.I*Df(Complex.I))`; `localDbarForm f z` is this coefficient times `dbarz`, where `dbarz(v)=star(v)`. No off-target smoothness or off-overlap analyticity is asserted.

## Actual presheaves on analytic opens

`ComplexFibreOpenLineDescent` restricts the original frame charts literally: source is the original source intersected with the analytic open; target is the original target intersected with its inverse-image condition. Coordinate functions and evaluated frame weights are unchanged. Its zero- and one-form coefficient spaces are complex submodules. The restriction maps are complex-linear, satisfy identity and contravariant composition, and form genuine `ModuleCat ℂ`-valued presheaves on the actual point topology. Top-open sections are explicitly complex-linearly equivalent to the previously accepted global descent spaces.

`LocallyRankOne L` is used only for actual chart-source coverage of an analytic open. It is not silently required by the algebraic operations on supplied indices. No new metric, Hilbert-space structure, smooth extension hypothesis or intrinsic analytic total bundle is introduced.

## Historical provenance and exact remaining joins

Both source bodies have source-specific 2026-10-08 successful checks. Historical receipts, commands, source pins and earlier failures remain separate from current imported-artifact/configuration-bound validation. The original integration repair gave distinct names to local topology instances without changing their values or mathematical proof bodies; its combined-import success is preserved in the receipt. No historical wrapper/concurrency evidence is reused as a resource authorization. This is executable recovery of existing mathematics.

These two checks do not yet prove the open dbar naturality join: `ComplexFibreOpenLineDbar` must separately identify the restriction-compatible differential and supply its original open representative definitions. Sheaf gluing, supported extension and finite-frame partition are a separate original branch. Both feed the later literal coefficient-to-test map. No sheaf exactness/cohomology, section-space topology/continuity, prescribed global metric/weak domain or physical Green/RQ/primed-determinant identification is inferred.
