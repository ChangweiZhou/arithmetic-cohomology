module

public import RequestProject.Mumford.OriginalOmegaCoefficientTensorCore

public import RequestProject.Mumford.OriginalOmegaCoefficientH0Core

public import RequestProject.Mumford.OriginalS6CartierAlgebraProjectiveCore

public import RequestProject.Mumford.OriginalS6CartierAlgebraCore

public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput
public import RequestProject.Mumford.LocalPositiveNormDeterminantIdeal
public import RequestProject.DRR.Divisor.NormLineProjective

/-!
# Actual original Cartier divisor coefficient modules are finite PROJECTIVE

The positive local norm theorem on determinant IDEALS needs genuine
arithmetic modules, not hypothetical finite free models:

  R = O_K, B = Gamma(E,O_E),
  P = Gamma(E,omega|E), T = Gamma(E,omega^2|E).

The previous original S6 module already supplies the literal
B-linear multiplication m : P tensor_B P ~= T from the original
dualizing-sheaf atlas. This module DISCHARGES the global module
finiteness, projectivity and invertibility inputs from the actual
finite-flat Cartier divisor geometry.

* B is finite over R by `curve_sections_finite`, and projective
  over R by the original finite-flat divisor H0 theorem plus the
  actual unit-sheaf H0-to-sections equivalence.
* P and T are finite R-modules by the existing geometric
  `curve_chart_finite`. They are projective R-modules because
  the genuine original divisor restricted H0 modules are finite
  projective, transported by `quotientH0ToChartSections`.
* P and T are invertible B-modules using the actual finite affine
  frame atlas and `rs_chartSec_invertible`, with the cover and
  compactness proved from the original Cartier immersion.

There is NO assumption that B, P or T has a global R-basis:
Dedekind projectives need not be free. The LOCAL bases needed by
the finite norm theorem become available only after localization
at a height-one prime. This deliberate distinction is essential
for genuine integral descent.

The exact S6 finite-place quotient determinant lattices for P and T
are still those of the original `originalOmegaQuotientChartData`
and `originalOmegaSquaredQuotientChartData`.

Source-only candidate: no Lean/Lake compilation or axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

/-! The same original Cartier algebra and its direct finite-morphism finiteness proof
are re-exported from OriginalS6CartierAlgebraCore. This broad facade is uncompiled. -/
attribute [local instance] originalCartierAlgebraInstance

variable (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

end ArithCoh.Mumford.OriginalS6Divisor

/-! Uncompiled compatibility facade: original imports and unmoved declarations retained; focused core declarations re-exported above. -/
