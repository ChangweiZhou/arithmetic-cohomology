# Claude's Parshin DRR audit — source-grounded remediation on existing DRR branch

**Date:** 2026-10-10. **Working branch:** `codex/drr-spectral-determinant-line-bridge-20261010`.  
**Read-only audit source:** `codex/parshin-ramification`, `docs/DRR/DRR_OPEN_ITEMS_2026-10-10.md`, commit `fda64a275e5a33c0605ad7438c00652c79653a2a`.  
**Authoritative merged main through:** `bde95356094340ea02694cdf593e5f2510d230cd`, integrated by our two-parent commit `f9f85159c590831c5139304e32ccda4849452deb` with no source-file overlap.

This note is a **precise map of proposed repairs and outstanding independent
geometric problems**. It does not turn a passed algebraic Lean theorem into a
claim that full DRR, Deligne's isometry, or Mumford's theorem is proved.
No files or commits on the Parshin report branch were modified.

## P1: metric orientation and h⁰ scaling regression — repaired definitions, CI pending

The determinant-line orientation used here is

```text
lambda := det H0 ⊗ (det H1)^(-1)
log(||s||_Quillen) = log(||s||_L2) - (log det' Delta0)/2.
```

The original `zetaLogNormCorrection := -(Re zeta'(0))/2` is
**+half log det'**. Therefore directly multiplying an L² norm by its
exponential is the opposite correction. The primary
`HeatZetaBridge.zetaScaledNorm` now multiplies by
`exp(-zetaLogNormCorrection)`; the formerly implicit *opposite*
convention is named `zetaDualScaledNorm`. The
`zetaScaled_isometry_iff_log_ratio` lemma was reoriented accordingly.

`DeligneConstantMetric.QuillenAnalyticData.quillen_def` and its
`rrMetric_quillen_analytic` consumer now use
`hQ = hL2 - logDet/2`, correcting the omitted factor 1/2.
The `constructedSpectralMetricCandidate` on the **modeled** complex
line was *already* inverse-oriented, so the new
`constructedSpectralMetricCandidate_eq_inverseTorsionNorm` checks
exact agreement with the corrected scalar zeta interface.

**Regression in actual algebra, not an assumed geometric scaling law:** 
if `h0` is the zero-mode count, `A` the heat constant and
`ell = log c`, then the separately required scaling laws

```text
log(L2_scaled/L2) = (h0/2) ell
log(det_scaled/det) = (h0-A) ell
```

formally imply

```text
log(Quillen_scaled/Quillen) = (A/2) ell,
```

independent of `h0`. The opposite sign yields
`(h0-A/2) ell` and **fails** this regression. Two
`by ring` Lean theorems record both outcomes.
**Neither scaling-law premise is obtained from the present regression.**

Focused gate: `RequestProject/Archimedean/DRRQuillenConventionAudit.lean`;
[Actions run 38075620925](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38075620925).
**Not reported passed as of this handoff.**

## P2: prohibit the fibre anomaly = genus constant field — repaired model, CI pending

Deleted the problematic `MetrizedDRRInput.anomaly_ag` field
(`anomaly = NC.a_g`). The actual norm defect
`m5NormDefect lamQuillen lamL2 1` is fibre-dependent and
cannot be the universal `a(g)` for general families.

The properly typed independent geometric proof obligation is now

```lean
DeligneUniversalComparison I :=
  m5NormDefect I.lamQuillen I.rhsArakelov I.mu = I.NC.a_g.
```

The `deligneComparison_cocycle` proves by literal norm-defect
functoriality that

```text
defect(Quillen -> Arakelov) =
    defect(Quillen -> L2) + defect(L2 -> Arakelov).
```

The `deligneUniversalComparison_iff` displays the necessary
cancellation of the fibre-varying anomaly. `totalDefect_constants`
and `totalDefect_ag_factor` now take an explicit
`hDeligne : DeligneUniversalComparison I` and do not infer that
condition from the individual Quillen-to-L² anomaly.
Their conclusions use `a(g) + c_g + shift_2pi`, rather than
incorrectly carrying another independent `delta_F` after assuming
a(g) for the wrong leg.

The separately named `arithmeticDRR_exact_isometry` adjusts
the target by its *observed defect*; its comment now accurately
describes this as an algebraic tautology, NOT a geometric universal
Riemann–Roch metric construction.

Focused gate: `RequestProject/DRR/ArithmeticDRRNormalizationAudit.lean`;
[Actions run 38075620925](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38075620925).
**No geometric a(g) comparison has been constructed here.**

## M2: actual smooth area-scaling transport — new geometric producer, CI pending

The accepted `ComplexFibreAreaScalingEnergy` already proves that
replacing actual `A` by `c A` for `c>0` multiplies the smooth
degree-zero Hilbert norm squared by `c`, while preserving the
uncompleted smooth dbar image into the actual degree-one L² space.

New source `ComplexFibreAreaScalingSmoothUnitary.lean` proposes
a genuine `LinearIsometryEquiv` between the actual smooth domain
norms, with pointwise coefficient action

```text
U_c := (sqrt c)^(-1) * coefficientPreservingAreaScaleEquiv.
dbar_(cA) (U_c f) = (sqrt c)^(-1) dbar_A f.
```

This is an explicit *operator-domain precursor*, not a supplied
relation between eigenvalue functions.

**Remaining M2 steps:** extend the smooth normalized map to the
completed degree-zero Hilbert spaces; transport the literal closed
dbar graphs and adjoints; derive `lambda_(cA)=lambda_A/c` for the
actual unbounded Laplacian with multiplicities; only then apply the
already accepted zeta scaling law to the actual operator. The
archimedean determinant-line metric still needs geometric identification.

Focused gate: `ComplexFibreAreaScalingSmoothUnitaryAudit.lean`;
[Actions run 38076085530](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38076085530).
**No new compile success is claimed here.**

## P7: independent source/axiom evidence for suspicious Mumford/Moduli modules

Existing accepted `Mumford/GeometricContinuationAudit` already has
2026-10-09 source-hashed focused receipts for 143 declarations and
only standard axioms; do NOT repeat or dismiss that accepted subwork.
Claude's P7 list is more specifically about other modules whose
local geometric assumptions and source status may have been overread.

New `RequestProject/DRR/ClaudeGeometricEvidenceAudit.lean`
imports the following nine *main-source* modules:
`Mumford/IntegralLinesOmegaSq`,
`Mumford/DelignePairingGeom`,
`Mumford/MumfordFiniteOrder`,
`Mumford/WeierstrassDiscriminant`,
`Mumford/MumfordTwoTorsion_TwoPrimary`,
`Moduli/DetCohomology`,
`Moduli/MumfordCanonical`,
`Moduli/MumfordRigidity` and
`Moduli/MumfordGlue_Triv`.

It requires each module to contribute at least one fully checked
declaration, traverses all selected declarations' transitive axioms,
and rejects everything outside `propext`, `Classical.choice`,
`Quot.sound`. As in the accepted Mumford audits, the source uses the
private-import environment because module mode is unsuitable for
that declaration traversal.

Focused gate:
[Actions run 38075836525](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38075836525).
**A successful audit means the *conditional* statements compile and use
only standard logical axioms. It does NOT supply the hypotheses named
`hsym`, `SerreLatticeData`, `MumfordPoweredData`, `tau_can`, etc.**

## P8: stale project descriptions repaired

The `README.md` no longer claims the current arithmetic-curve
`H0/H1` finiteness endpoint requires these as hypotheses.
The dated `docs/S4_C7_CHECKPOINT4.md` records the accepted proofs,
without claiming a theorem for arbitrary proper curves.
The headings of `docs/DRR_PROOF_ARCHITECTURE.md` and
`docs/DRR_DETERMINANT_API_AUDIT.md` now explicitly label their
source-only statements as historical, without erasing the original
provenance, and distinguish later checked Lean submodules from
the still-unproved complete geometric DRR.

## Remaining independent research obligations: not closed by this round

**Integral I1–I8.** Arbitrary-line (including vertical) CUBE and
canonical VAR1/VAR2; actual base twists and torsion; embedding-independent
omega and Serre normalization; arbitrary Deligne pairing rather than
`hsym` as a hypothesis; node cotangent gluing and localized c2 with
thickness; canonical generic + integral MUM-global isomorphism; and
actual geometric lambda2 comparison. The Parshin report's P3/P4/P5/P6
conditional/near-definitional warnings remain in force.

**Metrized M1–M9.** The uncompiled full degree-one original TT*
eigenbasis and geometric heat trace/positive zeta equality remain
on the current branch. M2 now has a proposed *smooth unitary* producer
but still lacks closed spectral transport. Actual Quillen determinant
line, complex GAGA, S6-to-analytic integral identification,
Bott–Chern/Polyakov anomaly, actual Arakelov Green and Deligne
metrics, universal normalized isometry and degeneration-to-geometry
are **not** proved by the present scalar/interface fixes.

## Acceptance discipline

A source commit is not a Lean kernel receipt. Do not merge newly
modified source files into `main` without matching pinned Lean
4.28.0/Mathlib focused builds, source hash checks and acceptable
`#print axioms` output; continue repairing the first failing
producer. Audit failures are evidence, not work to paper over with
`sorry`, new axioms, circular `Prop` names or proof by authority.

The Parshin branch was used ONLY as read-only audit input; every
source update in this round is confined to the existing DRR working
branch. The main-history integration used a disjoint two-parent commit.
