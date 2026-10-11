# Global Mumford: critical path and fixed-section integration (2026-10-11)

**Source branch:** `codex/global-mumford-fixed-section-20261011`, based on `codex/drr-branch@4e15c6d8d091084bf4ee1fd9fc85e7376764a2a8`. **Validation status: source candidate only.** There is no Lean/Lake executable and no pinned Mathlib cache in this environment. The new modules and `#print axioms` audits have NOT been kernel-checked. No claim of global Mumford or full DRR is made.

## The exact unresolved dependency chain

1. **CP1—geometric producer (OPEN):** construct a canonical, nonzero generic Mumford comparison section `c` from the **original** structure-sheaf determinant and **norm-defined** Deligne self-pairing, with the correct Mumford normalization. Prove its cover/model/frame independence, signs, and base-change compatibility. An arbitrarily chosen equivalence of one-dimensional K-spaces is not acceptable. The existing `CriticalPathUnitSerre` isomorphism `lambda(O) ≃ lambda(omega)` proves only a constituent.
2. **CP2—orders for the very same section (OPEN):** show `sectionOrd_v(c; J · 1) = delta_v` using the original global arithmetic surface and its nodal or lci cotangent complex, including thickness, residue degree, collisions of nodes over one prime, chart/gluing compatibility, and conductors outside semistable geometry. The repository computes local node cokernels, their determinant and finite boundary; it does **not** yet show that the canonical Mumford section has those orders.
3. **CP3—integral descent (CONDITIONAL, already substantial):** `Mumford/CriticalPathLocalGlobal` produces an actual integral-lattice trivialization when a **given** rational section has the right orders. `DRR/Noether/MumfordSectionBridge` separately proves the correct finite/infinite arithmetic-degree ledger. This iteration connects both consumers with *one identical scalar and one identical original fractional lattice*, and incorporates the actual node cotangent boundary.
4. **CP4/5—full algebraic DRR (PARTIAL):** extend horizontal presentation CUBE/relative RR to **every** invertible sheaf with canonical line maps, Serre duality, signs and base change; then compose CP3 to prove the frozen general algebraic DRR.
5. **CP6—metric isometry (OPEN):** true determinant-line GAGA, the actual Quillen and Deligne/Faltings metrics, Bott–Chern anomalies and archimedean constants. The one-generator metric model does not establish this.

Frozen target remains
`lambda(L)^12 ≃ O(Delta) ⊗ <omega,omega> ⊗ <L,L ⊗ omega^(-1)>^6`,
as a canonical metrized integral-line map with the required singular-fibre discriminant correction—not merely a Picard-class relation.

## New source and precise mathematical advance

* `RequestProject/Mumford/CriticalPathScalarRigidity.lean` establishes the **literal lattice/frame identity**
  `lineSpan J s = lineSpan (J * (c^(-1))) (c s)`
  and computes `coeffIdeal` and `sectionOrd` in the rescaled frame. For a fixed geometric divisor `delta`, preservation of every local order is **equivalent to** `(c^(-1)) = (1)` as a fractional ideal. Hence CP2 cannot eliminate the base-unit scalar ambiguity in CP1. Its consequences for the genuine infinite-place norm must not be suppressed.
* `RequestProject/DRR/Noether/MumfordIntegralNodeDescent.lean` takes the original `J = lambda.lattice^12 * kappa.lattice^(-1)` and *the same* nonzero scalar `c` as the number-field Noether ledger. It passes to `Jc = J*(c^(-1))` before invoking `correctedMumfordTrivialization`; otherwise the map would silently change the original lattice. **Conditional on the actual CP2 local-order theorem for `c`**, it yields a real `O_K`-linear equivalence of the corrected integral lattice to `O_K`.
* The specialized theorem uses actual `cotangentNodeMultiplicity = thickness × residueDegree` from `CotangentBoundaryDiscriminant` and `nodeDiscriminantDivisor`, not a freely prescribed discriminant class. The arithmetic-degree endpoint includes the **actual** `boundaryCorrection` and retains `infiniteDefect`. No metric-isometry or anomaly-cancellation hypothesis is hidden.
* Separate focused `#print axioms` modules cover each added producer/consumer.

## Geometric vs. fractional-line boundary (critical)

The parameters `lambda kappa : MetrizedFractionalLine K` in the new
Noether bridge are the existing **fractional-line ledger**, **not yet**
the canonically transported original `arithmeticLambdaLine C O` and
norm-defined geometric `<omega,omega>` of a particular
`LCIProjectiveFlatRelativeCurve K`. The latter comparison is an
additional genuinely open geometric/line-level dependency, not merely
a notation change. In particular,
`DRR/MumfordS4FractionBridge.lean` currently provides conditional
**class-level** links using principal factor transport; it does not
supply the required canonical comparison of the chosen actual lines,
their generic sections, and the Quillen/Deligne metrics.

Consequently the new linear equivalence is a **conditional
fixed-section lattice** milestone in CP3, not a geometric proof of
MUM-int. Its name `original_mumford_...` means that it keeps the
*original Noether input scalar* instead of replacing it by a free
comparison scalar; it does not certify the original arithmetic surface.

## Remaining explicit theorem parameters

* The **canonical generic section `c`** is still unconstructed. It must come from the real generic determinant/Deligne pairing, not an input labeled `MumfordIso`.
* `hOrders` expresses the **geometric comparison of that same section with the global nodal cotangent divisor**; it cannot be discharged by naming a structure containing the desired equation.
* `hTensor : finrank_K(K ⊗_K K^∨)=1` is elementary linear algebra left explicit pending a focused check with the pinned Mathlib dimension APIs. It has no Mumford-specific content.
* The given local node models have not yet been shown to form the original surface's entire global lci cotangent-discriminant packet. A line-level identification and its base-change coherence remain necessary.
* The constructed map is canonical **relative to the supplied original generic section**. Proving global canonical normalization and actual Quillen/Deligne isometry are distinct tasks.

## Validation gate and next iteration

Compile `RequestProject.Mumford.CriticalPathScalarRigidityAudit` first, then `RequestProject.DRR.Noether.MumfordIntegralNodeDescentAudit`, in a checkout with Lean 4.28.0 and the pinned Mathlib cache. No broad project rebuild or GitHub Actions reruns are needed just to inspect this source candidate. Check that no forbidden proof escapes or nonstandard axioms appear; `#print axioms` files are **requests for** kernel audits, not receipts.

**Next mathematical proof:** produce the original smooth generic-fibre determinant-to-norm-Deligne map with its scalar explicitly pinned, then show that its local image under the proved nodal cotangent exact sequences has the required order. Do not spend another round reproving the fractional-ideal descent or the thickness/residue-degree sum: those are already present.
