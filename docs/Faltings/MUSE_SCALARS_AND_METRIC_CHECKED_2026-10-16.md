# Checked Muse residue scalars and formal metric identities — 2026-10-16

This checkpoint adds nine checked producers and two executed audits with 40 axiom reports: seven for actual residue scalars and 33 for the conditional formal metric package. One separately labeled **UNCOMPILED COMPATIBILITY FACADE** is included atomically to relocate the `DetLattice` declaration owner. That facade is not a checked proof result or a whole-branch build.

Parent: `d0ba5c046b9362423fb3dd3a54bae948d8032389`, existing `codex/faltings-branch`. Scalar provenance: Muse `4c9f8113e70a4045c34dbb9aa20f12413291322b`. Metric provenance: Muse `6d31183ff29c18a0b27389517b6f6ff9ad9a2cfd`.

## Checked residue-scalar construction

`ResidueFieldScalarsCore` constructs the actual scheme residue field `kappaV`, its field instance, the residue-field action on global sections of the full vertical fibre, and the reduction map from the ring of integers. `baseHom_comp` and `residueScalar_compat` prove functoriality and scalar compatibility from the fibre pullback square. The hypotheses are a number field, a height-one base prime, and `ProjectiveFlatRelativeCurve K` for the fibre statements. The retained declaration bodies match the scalar-only Muse extraction; broad imports and an unused namespace opening were removed.

Finite-dimensional H0/H1, higher-cohomology vanishing, and complete `FibreCohomologyFiniteness` assembly remain open. This is the full-fibre scalar construction; the existing actual original-component geometry is retained, and its literal cohomology/scalar attachment still requires a separate adapter. H1 and the intrinsic constants-field degree are preserved.

The excluded full Muse vanishing route remains blocked by eight missing Mayer–Vietoris-related official artifact families. Existing archives remain quarantined. This packet does not acquire, extract, promote, or integrate that route.

## Checked conditional formal metric package

The eight producers are `SurfaceData`, `CalcPairing`, `ArakelovSetup`, `MetrizedBundle`, `AdmissibleMetrics`, `DetCohomologyDefs`, `Mumford.DetLatticeCore`, and `DetCohomologyGeometric`. They check the abstract pairing/degree identities, operations on formal metrized bundles, Green-pairing multiplicativity, residue-normalization consequences, and projections/comparisons from supplied metric data. The audit imports the already checked normalization root alongside the metric root; its 33 reports concern the metric declarations only.

`CanonicalGreenData` assumes divisor-additive `greenPair` and its identification with `fibScale`. Multiplicativity follows, but nontrivial divisor dependence is not proved. `ResidueNormData`, the normalized mean/Green laws, `FaltingsTheorem1`/`DetSystem`, and `DetLineComparison` remain inputs. `FaltingsTheorem1Complete` packages these inputs; its projection theorems do not construct them. `DetLineComparison` assumes a realization to nonzero fractional ideals and a positive archimedean norm agreeing with `detScale`. Actual determinant RΓ, an Arakelov-degree splitting theorem, an actual residue operator/measure, and analytic metric construction are not supplied. This scope statement governs interpretation of stronger introductory comments in immutable upstream sources.

## Explicitly uncompiled compatibility facade

The live parent `Mumford/IntegralLinesOmegaSq.lean` was byte-verified against SHA-256 `09cc15707047cf6a60ae389e1008a65918884a28de0e71b296a2f9965c50c70f`. Its original `DetLattice` structure block is reproduced byte-for-byte by the checked `DetLatticeCore`, under the same namespace. The one facade change replaces the fractional-ideal import with `DetLatticeCore`, removes precisely that duplicate structure block, and adds the explicit uncompiled status. All other declarations and proof bodies are preserved. This prevents the known duplicate-owner collision at source level; elaboration of the full facade or aggregate branch is not certified.

The full facade has not been compiled. `GenericLine`, `GlobalMumford`, and `RootDescent` lack accepted receipts in the inspected work trees. `Mathlib.LinearAlgebra.PiTensorProduct.Basis` and `Mathlib.Algebra.Module.Lattice` are missing from the pinned official artifact environment. No installation, extraction, facade compilation, or active-workspace facade replacement was attempted. The prior inactive candidate and diff are retained in local provenance; only its status comment was updated for publication.

## Evidence and remaining work

The scalar gate completed on 2026-10-16 at 16:55:07 UTC; the metric gate completed at 16:50:01 UTC. All nine producer exits and both audit exits are zero, with empty compiler stderr. All 40 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs. The 53-source checked/audit closure is exact: 42 dependency sources already match the parent byte-for-byte, and 11 checked source/audit files are added. The compatibility facade is outside those audited closures. No new donor sources are needed.

See the [compact checked receipt](../../verification/faltings-muse-scalars-metric-20261016/CHECKED_RECEIPT.json), [scalar audit output](../../verification/faltings-muse-scalars-metric-20261016/MuseResidueScalarsAudit.log), and [metric audit output](../../verification/faltings-muse-scalars-metric-20261016/MuseMetricNormalizationGateAudit.log). Historical preparation-era “uncompiled”, “inactive”, and “not cleared” labels in retained evidence refer to their earlier checkpoints; the executed gates establish only the exact checked sources identified here. The facade remains explicitly uncompiled.

Proper-component finite H0/H1 and Euler attachment, cycle-length/residue-degree, native insertion/exact-row, geometric curve RR/adjunction/intersection, actual determinant/metric constructions and analytic comparison, and the full arithmetic Riemann–Roch theorem remain open. Existing conditional normalization and defect results retain their hypotheses. No full Muse merge, whole-branch build, or CI pass is claimed.
