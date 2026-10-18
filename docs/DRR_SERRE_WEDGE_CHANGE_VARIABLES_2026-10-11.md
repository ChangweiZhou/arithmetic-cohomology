# DRR CP6: weighted analytic Serre wedge change-of-chart

Branch: `codex/drr-branch`. Date: 2026-10-11.
**Verification status: candidate Lean source; no new Lean compiler receipt.**

The prior DRR work established the exact original chart coefficient identity
`complexFibreSerreWedgeCoefficient_transition` (for the product of the
L-valued (0,1)-coefficient and the complementary holomorphic coefficient).
It proved this product has the factor `star(T') * T'`.

The separately pre-existing
`complexFibreFrameTransition_complex_integral_image` gives the actual
complex-valued change-of-variables theorem with real Jacobian
`Complex.normSq(T')`, for the original partial holomorphic chart
transition and ANY measurable subset of its full original overlap.

New source:
`RequestProject/Archimedean/ComplexFibreSerreWedgeChangeVariables.lean`

1. Define the literal oriented wedge density from `form01`, `form10`,
   `wedgeOne`, and `orientedCoefficient`, without an arbitrary metric.
2. Recover the exact `2 * Complex.I` sign from the original real orientation.
3. Prove its Jacobian transition from the **actual** source line and chart laws.
4. Prove change of integral for any measurable overlap subset and arbitrary
   complex receiving weight `κ`; this includes the unweighted corollary.

The receiving weight is important for the later refinement of the
finite partition of unity. The theorem is a genuine local integral
identity, rather than an independent `SerreGagaPairingData` field.

Outstanding noncircular geometry:
- identify the original algebraic `omegaAdj ⊗ L⁻¹` sheaf under
  complex fibre base change with the original complementary coefficient sheaf;
- construct the algebraic cup/residue cochain and identify it with the
  oriented analytic integral at the correct `2πi` normalization;
- prove global partition independence and `H^0` GAGA, then derive `H^1`
  GAGA and the actual integral-to-complex determinant comparison.

Do not infer global trace compatibility, a Quillen isometry, or a successful
Lean build from the existence of this source.

Focused audit commands, if a Lean toolchain is available:

```
lake build --no-cache RequestProject.Verification.ComplexFibreSerreWedgeChangeVariablesAudit
lake env lean RequestProject/Verification/ComplexFibreSerreWedgeChangeVariablesAudit.lean
```

## Source-level repair

The source audit detected the older producer already uses the name `complexFibreSerreWedgeCoefficient_transition` for the **unoriented product of original coefficients**. The new theorem about the **oriented wedge coefficient** was renamed to `complexFibreOrientedSerreWedgeCoefficient_transition`; the proof deliberately calls the original producer by its unchanged name. This avoids a duplicate declaration. The same audit name was updated. No Lean build receipt is claimed.
