# Actual smooth partitions and line descent: checked executable recovery

Checked on 2026-10-15 against Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; publication base `1d5719b54ee618287dc08f1775fa94d72e6c457d`.

## Current focused acceptance

- Session **74804** passed unchanged `ComplexFibreSmoothPartitions` and its unchanged original **four-report audit**.
- Session **84115** passed unchanged `ChartFrameDbarCovariance`, `ComplexFibreSmoothLineDescent`, and the unchanged original **six-report descent audit**.
- All five stages passed ordinary **180-second / 6500-MiB / one-thread** limits. All ten reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Both captures preserve clean compiler/lock/marker postchecks. No historical resource exception or whole-branch build is used.

The [five-terminal receipt](../../verification/wentworth-actual-smooth-partitions-descent-recovery-20261015/receipt.json) binds every terminal, source/configuration, setup/compiler log, stderr, exit, input manifest and accepted family. The [partition audit](../../verification/wentworth-actual-smooth-partitions-descent-recovery-20261015/smooth-partitions-audit.log) and [descent audit](../../verification/wentworth-actual-smooth-partitions-descent-recovery-20261015/smooth-line-descent-audit.log) are retained verbatim. All three producers and both audits already match the pinned remote branch byte-for-byte, so no Lean source is reuploaded. The exact 86-source closure matches the base; all 84 accepted producer families and 1176 recorded artifact facets were rehashed.

## Actual carrier and subordinate smooth partitions

The carrier remains `ComplexRationalPoint C σ` with `complexRationalPointTopology C σ` and its unchanged actual chosen-chart atlas. The generic-fibre hypothesis `SmoothOfRelativeDimension 1 (genericFibreMap C)` remains explicit. Analytic full-overlap transitions restrict to a real smooth manifold. Separately proved actual Hausdorffness and compactness then construct a real smooth partition subordinate to each supplied analytic-open cover, with topological supports inside the specified opens. The ordinary real-smooth pullbacks through actual global and frame charts are proved. This is not yet the later finite-frame partition construction; no finite frame cover or coefficient-test attachment is asserted here.

## Target-only coefficient and form descent

For `L : C.X.Modules`, the degree-zero carrier consists of complex-valued families defined only on the genuine frame-chart targets. Smoothness means existence of an ambient function smooth over ℝ on the actual target and equal to the family there. Off-target values are auxiliary witnesses, not section data. The descent law uses the already constructed algebraic coefficient on the full literal overlap: `f_i(z) = g_ij(z) * f_j(T_ij(z))`.

Degree-one values are actual continuous real-linear anti-complex one-forms `ℂ →L[ℝ] ℂ`, with `A(a*v)=star(a)*A(v)` and genuine frame-weighted derivative pullback. Both carriers are complex submodules. No linearity or global smoothness of the chosen ambient representative is assumed. The exact smoothness/restriction specification of that representative is proved.

Algebraic operations on supplied frame indices do not require `LocallyRankOne L`; full point coverage does require that explicit hypothesis in the previously proved covering theorem. The actual point topology, frames and full overlap are unchanged. The local differential normalization remains `(2:ℂ)⁻¹*(Df(1)+Complex.I*Df(Complex.I))`, with `dbarz(v)=star(v)`. `ChartFrameDbarCovariance` proves local product/chain-rule identities under its explicit analytic derivative and eventual-equality hypotheses; it does not itself define a global differential on these spaces.

## Historical provenance and remaining boundary

These are unchanged original source bodies with source-specific 2026-10-08 successes. Historical focused receipts and failed earlier elaboration/audit-header attempts are kept separate from the new input/configuration-bound validation. Historical broad wrapper/concurrency evidence is not current resource authorization. This is executable recovery of existing mathematics, not a new mathematical closure or an entire-branch certification.

The next exact original source is `ComplexFibreGlobalLineDbar`, which must receive its own focused validation. This packet makes no global differential, intrinsic analytic bundle, operator-topology/continuity or sheaf-cohomology claim. The later open descent/supported extension, finite-frame partition and literal coefficient-to-test map remain distinct restoration steps. Prescribed Arakelov metric/weak-domain and physical Green/RQ/primed-determinant identifications retain their source-specific open statuses.
