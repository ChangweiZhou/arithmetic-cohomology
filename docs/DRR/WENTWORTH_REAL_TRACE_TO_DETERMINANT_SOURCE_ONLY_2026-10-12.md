# Wentworth continuation, Fourier core and plumbing: source-only iteration (2026-10-12)

## Scope and evidence

Write branch: `codex/wentworth-branch` only. This iteration did **not** create another branch, run Lean, use `lake`, dispatch CI, or launch an autonomous coding agent. Every newly introduced `.lean` and `Audit.lean` file below is an **uncompiled source candidate**. It has no passing kernel log, exact-source audit receipt, or recursively checked axiom report. Previous receipts apply only to their corresponding exact historical sources.

The new source files were published through GitHub on the branch and individually retrieved for text-level inventory. Text/source presence is not Lean kernel certification. `#print axioms` declarations are inspection *requests*, not accepted outputs.

## A. Original boundary scalar witnesses and H¹

1. `ComplexFibreOriginalRealTraceAbsDGraphCore.lean` (prior source-only producer) constructs original unweighted scalar chart values, the original signed real cosine/sine boundary witnesses, and H×H Fourier derivative pairs. It is *not* a geometric exterior-harmonic DtN core.
2. `ComplexFibreOriginalRealTraceAbsDExactRange.lean` removes the formal finite-real-span qualifier: the original smooth scalar → (trace, |D| trace) graph map is real-linear, hence its range is a submodule. Signed real Fourier polynomial graph points have single original smooth scalar witnesses; their real maximal |D| graph closure is represented by source-level proof terms.
3. New audit source: `ComplexFibreOriginalRealTraceAbsDExactRangeAudit.lean`.

The upstream `ComplexFibreHarmonicExteriorRealTraceFullDensity.lean` contains a separate source candidate for density of **actual smooth harmonic-exterior traces in real Haar L²**. Its proof uses the genuine radial/annular energy estimates, local real trace, original Dirichlet minimizer and exterior smooth cutoff realization. No L² → H¹ upgrade is implied by that result.

**Open A2:** the original exterior-harmonic DtN graph has not been proved a graph core for the maximal signed Fourier |D| plus bounded correction. Original scalar Fourier witnesses are NOT automatically globally harmonic exteriors. Equivalently, the remaining analytic obligation can be tackled through real harmonic Fourier lifts with *joint boundary/normal convergence*, or the true weak Robin (-1)-adjoint defect regularity established as a sufficient gate in `ComplexFibreGeometricExteriorDtNShiftDefect.lean`.

## B. Full real L² continuation and intrinsic maximal extension

4. `ComplexFibreExteriorContinuationRealL2Full.lean` links the independently constructed original harmonic real-trace density at the **inner radius** with the genuine geometric inner/outer trace-pair domain, taking care of the original larger-disk cutoff independence. It asserts the closure of that inner domain is the actual real-valued Haar E, not complex H, and defines a continuous full-E inverse-direction outer restriction with pointwise norm at most one.
5. `ComplexFibreExteriorContinuationRealRange.lean` restricts the completed outer trace to the genuinely real-valued codomain E, retains contraction, and transports the original zero Fourier coefficient to full completed E. The actual bounded direction is **outer restriction `E_R^{-1}`**, not unrestricted inward harmonic continuation.
6. `ComplexFibreGeometricExteriorDtNMaxFourierExtension.lean` constructs a literal closed real submodule
   ```
   Gmax = { (v,n) ∈ E×E | v∈D(|D|), n=|D|v + Q_geom v },
   ```
   where `Q_geom` is the already constructed original compact-surface bounded normal correction, not an arbitrary Q parameter. The upstream actual original **minimal** closed geometric DtN graph is embedded into this maximal graph; the converse is the unresolved geometric H¹ core.
7. Corresponding audit sources:
   - `ComplexFibreExteriorContinuationRealL2FullAudit.lean`
   - `ComplexFibreExteriorContinuationRealRangeAudit.lean`
   - `ComplexFibreGeometricExteriorDtNMaxFourierExtensionAudit.lean`

The maximal comparison graph is **not** identified with the original DtN closed graph and must not be substituted for it when defining the original jump zeta determinant.

## C. Signed Haar transfer correction, zero mode and trace ideal

8. `WentworthForwardSignedHaarComposedSum.lean` forms the actual operator-valued sum of the two-sided signed rank-one Fourier blocks composed with a bounded complex-linear right factor `E`. The existing ℓ¹ operator estimate gives
   ```
   ‖ Σₙ Vₙ(ε) E ‖_op ≤ ‖E‖ 4ε/(1−ε)³.
   ```
   For `0≤ε≤1/2` and `‖E‖≤K`, it yields `≤32Kε`. This is **operator norm**, not a Schatten-1/trace-norm theorem.
9. Audit source: `WentworthForwardSignedHaarComposedSumAudit.lean`.

**Open A3–A4:** construct a genuinely **complex-linear** extension of the original real geometric outer restriction, identify it with the right factor of the signed Haar series in the correct mean-zero sector, and identify the resulting operator with the actual jump remainder. Establish its trace-ideal realization, determinant continuity, true zero-mode/length/zeta scaling, and normalized geometric limit `1/2`. Norm convergence by itself does not prove that limit.

## D. Fay/plumbing collar

10. `WentworthReverseSharedFayCollar.lean` combines the *same* coefficient germs `h(t), f(t,z+t/z), g(t,z+t/z)` on a fixed polydisk with the original noncentral plumbing change `z_+ z_- =t`; it gives simultaneous uniform plus/minus coefficient bounds and exact Jacobian-weighted one-form gluing. In the shrinking annulus `|t|≤|z|²`, the transformed plus coefficient need not be separately uniformly bounded; the Jacobian-weighted minus coefficient is bounded.
11. Audit source: `WentworthReverseSharedFayCollarAudit.lean`.

**Open B1–B2:** construct the genuine compact family, cut cycles, A-period-normalized differentials and their actual parameter-uniform coefficient bounds. Attach the resulting period matrix, inverse, canonical Arakelov density and uniform neck estimates; the conditional Fay/period lemmas do not make those constructions.

## E. Bosonization-specific endpoints: unchanged actual geometric gaps

- **BFK and Dirichlet disk:** the geometric Dirichlet boundary Laplacian, BFK gluing with area, length and zero-mode factors, and the exact Euclidean Dirichlet disk zeta determinant are not constructed by these commits.
- **Anomaly:** the actual boundary Polyakov–Alvarez identity and all four degenerating terms must be attached. In particular the **outward normal derivative contribution tends to −1**, and must not be omitted.
- **Proposition 5.1:** `WentworthReverseProposition51.logQ_prop51_from_disk_jump_anomaly` remains a *conditional consumer*. Its inputs `hGluing`, `hDisk`, `hJump`, `hAnomaly` and gluing-defect limit must be actual constructions.
- **Genus constant:** moduli-independence, the actual genus-one anchor and Faltings-delta degeneration remain external/original-mathematical obligations; symbolic `wC0` and `wCg` are not the original geometric invariants.

Preserved normalization ledger (W08): `A_delta=4g_+g_-/(g_++g_-)`, `A_Q=2g_+g_-/(3(g_++g_-))`, `A_delta=6A_Q`,
`log C_disk=(2/3)log2−log(2π)−4ζ'_R(−1)−5/6`, jump normalized `1/2`, and
`−log C_disk−1+log2=−c_0/6`.

## Next acceptance requirements

1. Any attempt to verify this source-only iteration must use the exact pinned Lean and Mathlib environment, selected small import slices, and actual ordinary recursive axiom reports; it must be a **separate, explicitly authorized** action because compilation was prohibited for this iteration.
2. Do not declare geometric H¹ core, Schatten trace-ideal, jump determinant, BFK formula, full Arakelov plumbing, Proposition 5.1, or Theorem 1.3 completed until each original object and exact normalized identity is produced.
3. Reuse the current source modules rather than recreating detached abstract interfaces. Keep `Parshin` and all other branch topics untouched. All further commits, if authorized, belong to existing `codex/wentworth-branch`.

Tracking issue: [#70](https://github.com/ChangweiZhou/arithmetic-cohomology/issues/70).
