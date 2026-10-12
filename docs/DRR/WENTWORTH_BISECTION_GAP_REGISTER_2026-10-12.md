# Wentworth W08: dependency bisection and mathematical gap register
Date: 2026-10-12
Branch: `codex/wentworth-branch`
Method: backward theorem-dependency bisection from the bosonization constant; cross-check against the forward geometric/analytic producer files.
Scope: mathematical and source-level, NOT Lean acceptance. No compilation, Actions, or axiom audit run.

## Top-down binary bisection

**Terminal target:** Wentworth 2008 bosonization coefficient with original delta/Faltings normalization.

Split 1:
- **Downstream algebra**: reverse constants, genus recurrence, sign conventions and forward-half-to-log conversion are present as conditional Lean theorems (WentworthReverseAssembly.lean, WentworthReverseAssembly58.lean, WentworthForwardReverseJumpBridge.lean, WentworthConstants_*). This portion is not a proof of the real geometry.
- **Upstream analytic inputs**: several genuine unproved original geometric propositions remain (listed below).

Split 2 of the upstream analytic inputs:
- **Jump determinant arm** (forward §3 to Corollary 3.6) — original real-H¹ DtN closure, complexification, and the ACTUAL one-cap geometric correction identified with four signed rank-one families now have source candidates; the TWO-CAP physical plumbing jump and determinant remain.
- **Gluing/plumbing arm** (BFK §2, Fay/Arakelov §4, anomaly §5) — local calculations and reverse conditional assemblies exist but the actual global family, zeta gluing and anomaly comparison are still necessary.

Split 3 of jump arm:
- **Domain**: original real closed DtN graph equals original Fourier |D|+Q_geom on real H¹: WentworthOriginalGeometricH1CoreClosed.lean, source-only.
- **Complexification**: NEW source-level five-file development described below maps the ACTUAL closed real geometric graph to a complex-linear closed partial operator on the original Haar H, proves its full maximal signed H¹ domain, action |D|+Q_geom,C, and physical constant-kernel/zero-flux properties. This complexification still requires identification with a separately constructed original complex harmonic-source relation (do not conflate these).
- **Transfer**: WentworthGeometricSignedHaarRankOneMass.lean constructs geometric complex-Haar rank-one terms with summable nuclear mass O(epsilon); WentworthGeometricSignedHaarTransferOperator.lean realizes their sum as a bounded operator. This is now identified with one term of the ACTUAL compact-exterior DtN normal correction (with a separate extra-decay diagonal term) by the same-witness two-circle theorem and Fourier coefficient extensionality. It is still NOT the complete two-cap physical plumbing jump.

Split 4 of jump arm:
- The ORIGINAL single-cap scaled exterior normal/continuation/radius equation and rank-one decomposition now have explicit source-only candidates; the opposite plumbing cap, angular identification zw=t and two-sided jump normal have NOT yet been assembled in the same physical jump graph.
- Schatten-1/Fredholm or relative-zeta comparison with the primed determinant and logarithmic scaling is not proved, regardless of the established elementary rank-one mass estimate.
- The numerical model constant det'(2|D|)/(2pi)=1/2 is conditional on the standard zeta endpoint inputs in WentworthForwardJumpHalf.lean; identifying the geometric determinant with the model in the shrinking limit remains open.

## The new iteration — actual source files

1. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexGraphInclusion.lean`: defines the complexification of the ORIGINAL minimal closed real DtN graph by real/imag components; proves its inclusion in the genuine Fourier |D|+Q_geom,C graph.
2. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexGraphReverse.lean`: proves reverse inclusion via real/imag Fourier projection and the original real-H¹ Euler graph-core candidate; proves the complexified graph is closed.
3. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexPartialOperator.lean`: realizes this same graph as a complex-linear unbounded `LinearPMap`, proves its domain is the full two-sided maximal Fourier H¹ domain, and proves exact action, density and closedness.
4. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexZeroMode.lean`: transports the ORIGINAL geometric constant-harmonic graph into the complex operator, establishes that it kills the physical Haar constant and that every output has zero constant coefficient.
5. `RequestProject/Archimedean/ComplexFibreGeometricExteriorDtNComplexSmoothWitness.lean`: starting with real and imaginary pairs in the ORIGINAL smooth harmonic exterior DtN relation (not in an invented complex graph), places their combined value/normal in the newly constructed closed complex DtN operator graph and proves uniqueness of its resulting normal. This is a one-way geometric smooth witness bridge, not yet a full physical complex PDE equivalence.

The word "actual" here means the sources reference the previously constructed ORIGINAL compact-fibre real geometric DtN graph. It does NOT certify these source candidates by kernel evaluation, nor does it equate this constructed complexification with an as-yet unconstructed physical complex harmonic-source graph.

## Ranked remaining mathematical gaps (not build errors)

### G1 — original PHYSICAL jump identity (first active frontier)

Goal: a theorem on the ORIGINAL neck/gluing boundary, not a free bounded multiplier:

`N_epsilon^physical = [explicit principal 2|D| and zero-mode/length terms] + [the genuine geometry-linked transfer and original exterior normal contributions]`

with signs/orientations, radius and Haar-vs-arclength normalization checked, on the full complex H¹ graph (or the appropriate mean-zero reduction), with the SAME geometric harmonic representatives on both sides.

Producer requirements:
- identify complexified real harmonic representatives with the actual complex harmonic exterior relation, including boundary trace and scaled normal;
- form the two original sides of the glued jump, taking both outward normal signs correctly;
- apply the existing original two-circle Wronskian/Robin identities and exterior continuation to those SAME representatives;
- prove the operator equality to the constructed two-sign transfer series, including the constant sector and any other bounded geometric correction.

The new source-level same-witness two-circle argument identifies the transfer and diagonal as the REAL one-cap Q_geom correction. That is stronger than a candidate nuclear series. It still does NOT prove equality with the TWO-SIDED physical neck jump N_epsilon^physical, whose construction is missing.

### G2 — actual jump spectral determinant, W08 Proposition 3.5/Corollary 3.6

Once G1 is proved, establish a precise trace-ideal or equivalent relative-zeta framework for the ORIGINAL geometric jump and the positive mean-zero model 2|D|. Prove convergence of its primed determinant, the boundary length normalization, and the actual limiting ratio 1/2. The special Riemann-zeta values alone cannot substitute for convergence of geometric determinants.

### G3 — genuine BFK and Dirichlet disk normalization

Construct and prove the gluing determinant factorization for the original cut compact Riemann surfaces and the shrinking Euclidean disks, including zero modes and the exact zeta normalization. Local Green/annulus calculations are only prerequisites.

### G4 — global separating plumbing and anomaly

Attach the already derived collar/Fay estimates to an ACTUAL compact separating plumbing family with normalized holomorphic forms, period matrix, prime form, Arakelov density and the precise Polyakov-Alvarez four-term anomaly (5.4),(5.6),(5.7),(5.8), rather than independent functions satisfying assumed estimates.

### G5 — actual delta degeneration, Faltings relation and genus-one anchor

The reverse recurrence is conditional on independent delta and determinant formulae and a base genus-one normalization. The final bosonization coefficient also needs these inputs in the SAME metric and period conventions; the named `faltingsBridge` in WentworthWiring.lean is an explicit hypothesis, not a theorem about actual metrics.

## Dependency order for the next agent iteration

`G1B opposite-cap original geometry + plumbing involution zw=t -> actual two-sided physical jump normal -> G2 determinant limit`. One-cap real/complex normal identity and explicit rank-one nuclear witness are now source-level candidates.
In parallel the remaining original family/formal BFK/disk/anomaly leaves constitute G3-G5. Do NOT spend time regenerating Fourier diagonal rank-one estimates, model zeta arithmetic, or conditional recurrence algebra unless a source-level mathematical contradiction is found.

## Source-only / branch divergence notes

- The earlier five files and this iteration's Wentworth source modules are ALL UNCOMPILED proof candidates; do not report them as checked Lean theorems.
- This branch had diverged from `main` at the prior audit (79 commits behind, 575 ahead then). No merge or branch creation was attempted in this iteration. Reinspect main before merging and avoid overwriting unrelated project changes.
- No literal compilation, GitHub Actions run, or axiom certification was initiated per instruction.

## Bisection continuation: single-cap geometric normal-to-rank-one junction (2026-10-12)

**Result status: SOURCE-LEVEL PROOF CANDIDATES COMMITTED, NOT KERNEL-VERIFIED.**

The original one-cap geometric DtN correction now has a proposed operator-level equality on the *actual complete two-sided complex Haar L²*:

```
epsilon := exp(a-b),   m=|n|,   L=b-a>0
Q_geom,C := Lambda_ext,C - |D|
Q_geom,C = A_epsilon - T_epsilon

(A_epsilon f)^hat(n) = 2m epsilon^(2m)/(1-epsilon^(2m)) * f^hat(n)
(T_epsilon f)^hat(n) = 2m epsilon^m/(1-epsilon^(2m))
                           * (E_R,C^(-1) f)^hat(n),   n != 0
(A_epsilon f)^hat(0) = (T_epsilon f)^hat(0) = (Q_geom,C f)^hat(0) = 0.
```

The formula is derived from the same ORIGINAL compact-surface smooth real harmonic scalar's two physical circle traces and actual radius-scaled outward normal, not from a separate postulated normal or detached scalar Fourier model. The original completed real harmonic outer restriction is proved to agree with the outer trace on each original smooth harmonic witness; original real harmonic core L² density and the real/imag complex Haar decomposition then extend the equation. On the complete complex H¹ domain of the closed geometric DtN, the proposed unbounded operator identity is

```
Lambda_ext,C f = |D| f + A_epsilon f - T_epsilon f.
```

Individual rank-one summands (two signs for each annulus term, two for each geometric transfer term) are made explicit, not merely rank-two operator norm bounds. Their four-series nuclear presentation mass is bounded by

```
4 epsilon²/(1-epsilon)³
 + 2 ||Re_H|| * 4 epsilon/(1-epsilon)³.
```

**New source modules:**
- `ComplexFibreGeometricExteriorTwoCircleNormalIdentity.lean` — actual physical normal vs two-circle real harmonic traces.
- `ComplexFibreExteriorContinuationOriginalSmoothAgreement.lean` — completed real-Haar outer continuation equals original smooth outer trace.
- `ComplexFibreGeometricExteriorDtNTrueTransferCore.lean` — Q on the original smooth real harmonic core.
- `ComplexFibreGeometricExteriorDtNTrueTransferFullReal.lean` — real L² density extension.
- `ComplexFibreGeometricExteriorDtNTrueTransferFullComplex.lean` — canonical full two-sided complex-Haar extension.
- `ComplexFibreGeometricExteriorDtNTrueTransferClosedNormal.lean` — same equation for closed unbounded actual complex DtN H¹ graph.
- `WentworthTrueTwoCircleHyperbolicWeights.lean` — derive exact hyperbolic A/B scalar weights and physical radius ratio.
- `ComplexFibreGeometricExteriorDtNTrueTransferModalFactor.lean` — signed modewise Q = diagonal - continuation factor.
- `WentworthTruePhysicalSignedTransferCoefficient.lean` — match the B coefficient to the original two-signed rank-one transfer weight, including negative modes.
- `WentworthForwardSignedHaarAnnulusDiagonal.lean` — create the positive/negative diagonal operator series and its O(epsilon²) operator bound.
- `WentworthSignedHaarOperatorCoefficientSum.lean` — continuous signed Fourier functional and termwise operator-norm tsum evaluation.
- `WentworthSignedHaarSeriesFourierSelection.lean` — exact +/- Fourier mode selection for annulus diagonal series.
- `WentworthGeometricSignedHaarTransferFourierIdentification.lean` — exact signed Fourier coefficients of the ORIGINAL geometry-composed rank-one transfer sum.
- `WentworthActualGeometricDtNRankOneDecomposition.lean` — actual original geometric Q = A - T equality as complete bounded operators, and quantitative operator norm bound.
- `WentworthActualClosedGeometricDtNTransferAction.lean` — actual unbounded closed geometric DtN action on full H¹ and quantitative normal error.
- `WentworthActualAnnulusRankOneNuclearMass.lean` — separate +/- Hilbert rank-one pieces and total individual nuclear mass O(epsilon²).
- `WentworthActualGeometricDtNNuclearWitness.lean` — literal four signed rank-one families and their combined individual norm sum bound.

### Current mathematical bisection stop

**G1A (one cap)** is now SOURCE-LEVEL CLOSED, contingent on source proof acceptance: real/complex physical scaled normal, original same-witness continuation, two-circle Wronskians, signed-Haar nuclear operator identity and unbounded H¹ graph equality.

**G1B (two caps) remains mathematically OPEN**: construct actual separating plumbing (z w=t), define its boundary seam and orientation-reversing angular coordinate map on the original Haar spaces (with arclength/radius normalization), attach BOTH independent original compact-exterior harmonic DtN operators to the same seam, and prove the physical outward normal jump is their correctly conjugated sum, including the true one-dimensional zero/length sector. A mere algebraic sum of operators or abstract unitary sewing assumption does not close this gap.

**G2 remains OPEN:** build genuine trace/Schatten or relative-zeta determinant framework for the ORIGINAL two-cap jump (after G1B), prove norm-to-determinant convergence and the normalized actual limiting ratio 1/2; the model special-value arithmetic and nuclear mass witness alone do not establish this.

**G3–G5 remain OPEN:** original BFK disk gluing, actual global separating plumbing/Fay/period/Arakelov anomalies and delta degeneration with genus-one anchor and normalization.

Nothing in this iteration constructs the global original (z w=t) family, the actual two-cap jump or its determinant, the BFK formula, or the normalized bosonization theorem. All new modules are source-only and have NOT been compiled, kernel-elaborated or axiom-audited at user instruction. No new branch or CI job was created.
