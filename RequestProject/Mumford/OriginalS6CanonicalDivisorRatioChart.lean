module

public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput
public import RequestProject.DRR.MumfordCanonicalDivisorRatio

/-!
# The original S6 canonical-divisor determinant ratio, now with genuine
# omega and omega-squared finite-divisor chart-section determinant targets

The original canonical-divisor comparison is an actual O_K-linear
equivalence

  lambda(O) tensor lambda(omega^2)^vee
    --> Q2^vee tensor Q1.

The preceding norm-input producer constructs geometric charts of
omega|E and omega^2|E from the SAME actual dualizing-sheaf atlas,
attaches their H0 determinant coordinates to the original S6 lattices
Q1 and Q2, and constructs genuine multiplication of the chart sections.

This module retains the ORIGINAL canonical-divisor comparison map, but
makes its target literally the determinant data on those genuine chart
section modules. In particular there is no new normalization scalar:
only `originalCanonicalDivisorRatio` and the already proved
`IntegralDeterminantData.pullback_lattice` are used. This is a
map-level original S6 consumer, not an arbitrary Picard comparison.

One hypothesis is the true geometric effective canonical presentation
`hCanon : omega(-E) ~= O` on the original curve. Neither a canonical
generic Mumford isomorphism nor its local orders are assumed here.

The quotient-line-to-local-exterior norm comparison, its descent,
Mumford-13 and metrics remain open. NO compilation was performed.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : ArithCoh.DRR.Divisor.AffineCommonFrames
      (omegaLine C).sheaf (omegaLine C).sheaf)
  (hCanon :
    twistDown E.ι (omegaLine C).sheaf ≅
      (unitLine C.toProjectiveFlatRelativeCurve).sheaf)

/-- This is the native, nonacyclic original S6 determinant insertion
ratio, with target expressed on the true omega|E and omega^2|E chart
section determinant data. The sections and original quotient lattice
agree by the genuine H0 and chart-sheaf transports. -/
noncomputable def originalCanonicalDivisorRatioToActualChart :
    originalInverseOmegaSquareRatio C ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K)
        (originalOmegaSquaredQuotientChartData C E a).lattice ⊗[𝓞 K]
        (originalOmegaQuotientChartData C E a).lattice) := by
  simpa only [originalOmegaSquaredQuotientChartData_lattice,
    originalOmegaQuotientChartData_lattice] using
      (originalCanonicalDivisorRatio C E hCanon)

/-- The comparison to actual chart-section determinant lines is a
genuine integral equivalence; in particular neither the original
nonacyclic S6 H1 data nor the finite-place lattice is discarded. -/
theorem originalCanonicalDivisorRatioToActualChart_bijective :
    Function.Bijective
      (originalCanonicalDivisorRatioToActualChart C E a hCanon) :=
  (originalCanonicalDivisorRatioToActualChart C E a hCanon).bijective

/-- The original inverse ratio has the same true S6 target for
ANY choice of finite omega atlas: changing its chosen geometric
chart presentations does not change the underlying integral lattice.
This does NOT yet prove coherence of the local exterior norm maps. -/
theorem originalChartRatio_target_lattice_eq
    (b : ArithCoh.DRR.Divisor.AffineCommonFrames
      (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaSquaredQuotientChartData C E a).lattice =
      (originalOmegaSquaredQuotientChartData C E b).lattice ∧
    (originalOmegaQuotientChartData C E a).lattice =
      (originalOmegaQuotientChartData C E b).lattice := by
  constructor
  · rw [originalOmegaSquaredQuotientChartData_lattice,
      originalOmegaSquaredQuotientChartData_lattice]
  · rw [originalOmegaQuotientChartData_lattice,
      originalOmegaQuotientChartData_lattice]

end ArithCoh.Mumford.OriginalS6Divisor
