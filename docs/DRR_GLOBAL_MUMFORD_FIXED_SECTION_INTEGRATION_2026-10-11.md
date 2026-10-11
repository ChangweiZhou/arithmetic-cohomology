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


## Iteration 2: coprime powered-map producer (2026-10-11)

New source:
- RequestProject/DRR/Noether/CriticalPathCoprimeProducer.lean
- RequestProject/DRR/Noether/CriticalPathCoprimeProducerAudit.lean

**Formalized source candidate, NOT kernel verified.** This is a focused
conditional way to eliminate both free CP1 scalar c and free CP2 hOrders.
Let I=lambda.lattice^12, H=kappa.lattice, B=the ORIGINAL
Noether.nodeBoundaryLine for an explicitly finite collection of nodes.
Suppose TWO real powered integral comparisons are provided:

    (a) I^m = (H B)^m,   (b) I^n = (H B)^n,
    gcd(m,n)=1, a,b≠0,

where (a) denotes the principal fractional ideal generated by a.
ArithCoh.Mumford.coprimeScalar_lattice constructs
q=a^(gcdA m n) b^(gcdB m n) and proves

    (q) I = H B.

The new orders_of_integral_scalar proves the precise inverse orientation:

    c=q^(-1),
    ord_v(c ; lineSpan (I H^(-1)) 1)
      = ord_v(Delta) = Σ_{z over v} thickness(z)*residueDegree(z).

No hOrders is supplied. The new node_integral_mumford_of_... gives
a genuine O_K-linear equivalence of the corrected fixed-section lattice,
and noether_degree_of_coprime_powered_node_comparisons gives the
arithmetic degree with the **same** q and its infinite-place defect
retained. There are also specialized endpoints whose actual node
multiplicities are the original quotient/cotangent-cokernel lengths
from CotangentBoundaryDiscriminant.

The new integral_comparison_scalar_unique_up_to_unit shows that any two
valid unpowered comparison scalars with the same integral source/target
have a principal quotient ideal equal to (1): they differ by a global
base unit. They are **not thereby canonical up to sign**, and the
Quillen/Deligne infinite-place normalization is untouched.

**Precisely what is still missing:** Neither powered comparison is
constructed from the original arithmetic curve. Deriving such maps
(e.g. via a functorial integral Adams-Riemann-Roch calculation or a
genuine geometric universal Mumford normalization) is a substantial
open input, and may be no easier than constructing the original
canonical generic Mumford section directly. The fractional-line
lambda/kappa are not yet identified by canonical line maps with the
original S4 determinant and geometric norm-Deligne pairing; neither
general lci discriminants nor actual Quillen isometry are proved.

**Validation:** the new source contains no admitted lemmas or user
axioms; the accompanying #print axioms file is a gate only. No Lean/Lake
toolchain was available locally, and neither focused compilation nor
transitive axioms were run. A separate symbolic valuation sign check
tested 10,000 integral-valuation inputs; it verifies the arithmetic
direction but does not replace the Lean compiler.

**Next direct mathematical target:** construct even ONE of the
powered maps as a geometrically defined map on the original determinant
complex, with its norm-Deligne/Delta target, and its generic-frame
normalization; otherwise resume the direct geometric CP1 section
construction. Do not mistake the conditional producer for global MUM.
