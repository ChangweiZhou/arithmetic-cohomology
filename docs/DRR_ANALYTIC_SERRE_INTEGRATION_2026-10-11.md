# DRR: analytic Serre trace/perfectness brought into the retained branch (2026-10-11)

Source: `main@bfffb76655dad92daef8c6facff1809e00f7b209`. Target: `codex/drr-branch`.
This is a **selective source integration** of fifteen original Archimedean
modules and three existing kernel-audit modules, with their Git blob SHA
unchanged. Every transitive import absent from the DRR branch but needed
by these endpoints was included. Every other direct import exists on the
DRR branch with the *same blob SHA* as on main. The Lean toolchain,
lakefile, and lockfile also agree.

## Concrete mathematical milestone

- `ComplexFibreHarmonicSerrePairing`: the actual oriented smooth-form
  wedge integral is `(2 * Complex.I) *` the original Hermitian
  form pairing and vanishes on genuine Dolbeault boundaries.
- `ComplexFibreAnalyticSerreEquivalence`: actual harmonic H1 classes
  are anti-linearly equivalent to complementary holomorphic coefficients.
- `ComplexFibreAnalyticSerrePerfectPairing`: the resulting genuine
  sheaf-H1 pairing with the complementary holomorphic coefficient carrier
  is *perfect*, with the oriented normalization preserved, and agrees
  with the original integrated form on smooth harmonic representatives.

These proofs are imported as the **original math**, not recreated as
anonymous Serre-pairing assumptions or a choice of arbitrary bases.

## Verification boundaries

- Existing original-main audit source:
  `RequestProject/Verification/AnalyticSerrePerfectPairingAudit.lean`.
- Existing original-main captured Lean output:
  `docs/Integration/Logs/actual-analytic-serre-2026-10-11/AnalyticSerrePerfectPairingAudit-actual-analytic-serre-perfect-pairing-audit-inner02-20261011T0636.log`.
  This output reports for the four printed perfectness/orientation
  endpoints exactly `[propext, Classical.choice, Quot.sound]`.
- A source scan of the fifteen imported files found no proof-escape
  declarations (`axiom`, `sorry`, `admit`, `unsafe`).
- **No new DRR-branch Lean build is certified by this integration
  alone.** The source hashes and direct dependency blobs match the
  previously audited main source. Do not treat a source port as a new
  branch-specific typechecking receipt.

## Remaining genuine critical path

The proved analytic perfect pairing has target
`Module.Dual ℂ (ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)`,
**not yet** the required
`Module.Dual ℂ ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth Ldual).H' 0 ⊤)`.
Construct and verify the *actual frame/Jacobian* identification
`ComplexFibreComplementaryHolomorphicSections ≃ H⁰_hol(ω ⊗ L⁻¹)`
using the original dualizing sheaf; then construct the **algebraic**
cup/trace perfect pairing and prove that the original analytification
maps preserve **both** cup and trace (including the `2i` orientation).
This is the geometric content needed to instantiate the current
`SerreGagaPairingData`; it cannot be supplied by defining the pairing
through the desired GAGA map.

Separately establish H⁰ GAGA for the two coefficients without
the missing rank-equality premise. Only then instantiate the already
present `GagaSerreTranspose` and `GagaDeterminantTransport`.

The **integral** step remains distinct: construct the natural
`𝓞_K`-finite-model determinant's base-change map to the original
complex algebraic-fibre cohomology determinant, retaining integral
torsion/Koszul normalization, and compose this very map with the
actual GAGA determinant map. An abstract Picard-class equation or
`IntegralDetData.ident` field is not this comparison. Neither a
Quillen metric identification nor a full DRR isometry follows yet.
