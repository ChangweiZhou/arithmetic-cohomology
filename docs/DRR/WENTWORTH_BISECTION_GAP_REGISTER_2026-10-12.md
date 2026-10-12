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
- **Jump determinant arm** (forward §3 to Corollary 3.6) — original real-H¹ DtN closure and signed-Haar geometry-linked rank-one series now have source candidates; the exact PHYSICAL jump factorization and determinant remain.
- **Gluing/plumbing arm** (BFK §2, Fay/Arakelov §4, anomaly §5) — local calculations and reverse conditional assemblies exist but the actual global family, zeta gluing and anomaly comparison are still necessary.

Split 3 of jump arm:
- **Domain**: original real closed DtN graph equals original Fourier |D|+Q_geom on real H¹: WentworthOriginalGeometricH1CoreClosed.lean, source-only.
- **Complexification**: NEW source-level five-file development described below maps the ACTUAL closed real geometric graph to a complex-linear closed partial operator on the original Haar H, proves its full maximal signed H¹ domain, action |D|+Q_geom,C, and physical constant-kernel/zero-flux properties. This complexification still requires identification with a separately constructed original complex harmonic-source relation (do not conflate these).
- **Transfer**: WentworthGeometricSignedHaarRankOneMass.lean constructs geometric complex-Haar rank-one terms with summable nuclear mass O(epsilon); WentworthGeometricSignedHaarTransferOperator.lean realizes their sum as a bounded operator. This is NOT the physical jump remainder until a geometric normal-trace identity identifies them.

Split 4 of jump arm:
- Exact original normal/radius equation linking the two boundary circles, the true exterior harmonic continuation, and the opposite cylinder normal has not yet been assembled in the same physical jump graph.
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

The existing rank-one transfer proves a candidate correction is nuclear; it does NOT prove it equals the correction of N_epsilon^physical.

### G2 — actual jump spectral determinant, W08 Proposition 3.5/Corollary 3.6

Once G1 is proved, establish a precise trace-ideal or equivalent relative-zeta framework for the ORIGINAL geometric jump and the positive mean-zero model 2|D|. Prove convergence of its primed determinant, the boundary length normalization, and the actual limiting ratio 1/2. The special Riemann-zeta values alone cannot substitute for convergence of geometric determinants.

### G3 — genuine BFK and Dirichlet disk normalization

Construct and prove the gluing determinant factorization for the original cut compact Riemann surfaces and the shrinking Euclidean disks, including zero modes and the exact zeta normalization. Local Green/annulus calculations are only prerequisites.

### G4 — global separating plumbing and anomaly

Attach the already derived collar/Fay estimates to an ACTUAL compact separating plumbing family with normalized holomorphic forms, period matrix, prime form, Arakelov density and the precise Polyakov-Alvarez four-term anomaly (5.4),(5.6),(5.7),(5.8), rather than independent functions satisfying assumed estimates.

### G5 — actual delta degeneration, Faltings relation and genus-one anchor

The reverse recurrence is conditional on independent delta and determinant formulae and a base genus-one normalization. The final bosonization coefficient also needs these inputs in the SAME metric and period conventions; the named `faltingsBridge` in WentworthWiring.lean is an explicit hypothesis, not a theorem about actual metrics.

## Dependency order for the next agent iteration

`G1 complex harmonic geometric source -> physical two-sided normal formula -> jump factorization -> G2 determinant limit`.
In parallel the remaining original family/formal BFK/disk/anomaly leaves constitute G3-G5. Do NOT spend time regenerating Fourier diagonal rank-one estimates, model zeta arithmetic, or conditional recurrence algebra unless a source-level mathematical contradiction is found.

## Source-only / branch divergence notes

- All five new files are UNCOMPILED proof candidates; do not report they are checked Lean theorems.
- The branch diverges from `main` (79 commits behind, 575 ahead as of this iteration). No merge or branch creation was attempted. Reinspect main before integrating source files and do not overwrite unrelated project changes.
- No literal compilation, GitHub Actions run, or axiom certification was initiated per instruction.
