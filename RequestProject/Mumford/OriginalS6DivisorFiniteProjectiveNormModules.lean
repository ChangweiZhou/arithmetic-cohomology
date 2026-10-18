module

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

/-- The ACTUAL original finite-divisor algebra, whose structural
R-action is the existing geometric baseHom of E. -/
noncomputable def originalCartierAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance originalCartierAlgebraInstance :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- The original finite-flat Cartier algebra B is finite over
the arithmetic base, directly from its genuine divisor H0. -/
theorem originalCartierAlgebra_finite :
    Module.Finite (𝓞 K) Γ(E.D, ⊤) := by
  exact curve_sections_finite C.toProjectiveFlatRelativeCurve E
    (fun _ => rfl)

/-- More strongly, the same actual finite-divisor algebra is
PROJECTIVE over O_K. Its cohomological source is projective by
finite flatness and the unit sheaf; the integral H0-to-sections
equivalence transports that projectivity to the actual B. -/
theorem originalCartierAlgebra_projective :
    Module.Projective (𝓞 K) Γ(E.D, ⊤) := by
  haveI := curve_unit_H0_finite C.toProjectiveFlatRelativeCurve E
  haveI : Module.Projective (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f))
        (SheafOfModules.unit E.D.ringCatSheaf) 0) :=
    H0_projective E (SheafOfModules.unit E.D.ringCatSheaf)
      (locallyRankOne_unit E.D)
  exact Module.Projective.of_equiv
    ((H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
      (SheafOfModules.unit E.D.ringCatSheaf)).trans (unitSecEquiv E))

variable (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- The original dualizing coefficient module P on the actual finite
Cartier divisor, in the original S6 quotient chart coordinates. -/
abbrev originalOmegaCoefficientModule :=
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤)

/-- The genuine product-sheaf coefficient module T, with the SAME
original dualizing atlas and the original squared cocycle. -/
abbrev originalOmegaSquaredCoefficientModule :=
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a), ⊤)

/-- Original omega|E sections form a finite O_K-module, without a
new global free-basis premise. -/
theorem originalOmegaCoefficient_finite :
    Module.Finite (𝓞 K) (originalOmegaCoefficientModule C E a) := by
  exact curve_chart_finite C.toProjectiveFlatRelativeCurve E
    (fun _ => rfl) (omegaLine C).sheaf (omegaLine C).rankOne
    (originalOmegaCocycle C E a)
    (originalOmegaRestrictedChartIso C E a)

/-- Original omega²|E coefficient sections are likewise finite
over O_K, proved from the ACTUAL tensor-squared sheaf. -/
theorem originalOmegaSquaredCoefficient_finite :
    Module.Finite (𝓞 K) (originalOmegaSquaredCoefficientModule C E a) := by
  exact curve_chart_finite C.toProjectiveFlatRelativeCurve E
    (fun _ => rfl) (omegaSquaredSheaf C)
    (omegaSquared_locallyRankOne C)
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredRestrictedChartIso C E a)

/-- The true original omega|E H0 module is finite projective
over O_K. Transport across the genuine H0-to-chart section
equivalence, not across a determinant-class identity. -/
theorem originalOmegaCoefficient_projective :
    Module.Projective (𝓞 K) (originalOmegaCoefficientModule C E a) := by
  haveI : Module.Projective (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :=
    curveAcyclicQuotient_projective C.toProjectiveFlatRelativeCurve E
      (omegaLine C).sheaf (omegaLine C).rankOne
  exact Module.Projective.of_equiv
    (quotientH0ToChartSections C E (omegaLine C).sheaf
      (originalOmegaCocycle C E a)
      (originalOmegaRestrictedChartIso C E a))

/-- Exactly the same finite-projective argument for the actual
omega²|E coefficient module; H1 does not enter because E is finite
flat over the base. -/
theorem originalOmegaSquaredCoefficient_projective :
    Module.Projective (𝓞 K)
      (originalOmegaSquaredCoefficientModule C E a) := by
  haveI : Module.Projective (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :=
    curveAcyclicQuotient_projective C.toProjectiveFlatRelativeCurve E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
  exact Module.Projective.of_equiv
    (quotientH0ToChartSections C E (omegaSquaredSheaf C)
      (originalOmegaSquaredCocycle C E a)
      (originalOmegaSquaredRestrictedChartIso C E a))

/-- The actual dualizing coefficient module is invertible over the
finite divisor algebra B. The original affine cover of E and its
true compactness follow from its original arithmetic atlas. -/
theorem originalOmegaCoefficient_invertible :
    Module.Invertible Γ(E.D, ⊤) (originalOmegaCoefficientModule C E a) := by
  letI := a.fintype
  exact rs_chartSec_invertible (𝓞 K)
    (originalOmegaDivisorOpens_cover C E a)
    (originalOmegaDivisorOpens_compact C E a)
    (originalOmegaCocycle C E a)

/-- The tensor-squared coefficient module is invertible over the
SAME finite-divisor algebra. No independent line-bundle isomorphism
is supplied. -/
theorem originalOmegaSquaredCoefficient_invertible :
    Module.Invertible Γ(E.D, ⊤)
      (originalOmegaSquaredCoefficientModule C E a) := by
  letI := a.fintype
  exact rs_chartSec_invertible (𝓞 K)
    (originalOmegaDivisorOpens_cover C E a)
    (originalOmegaDivisorOpens_compact C E a)
    (originalOmegaSquaredCocycle C E a)

/-- The genuine multiplication between these newly derived modules
is the EXACT original S6 chart-section multiplication, without
a new norm map or chosen determinant ratio. -/
noncomputable def originalOmegaCoefficientMultiplication :
    (originalOmegaCoefficientModule C E a ⊗[Γ(E.D, ⊤)]
      originalOmegaCoefficientModule C E a) ≃ₗ[Γ(E.D, ⊤)]
        originalOmegaSquaredCoefficientModule C E a :=
  originalOmegaChartMultiplication C E a


/-- The original B-balanced tensor product of omega|E with itself is
finite over O_K. The equivalence is the ACTUAL original chart
multiplication, not a hypothetical tensor/determinant comparison. -/
theorem originalOmegaTensorCoefficient_finite :
    Module.Finite (𝓞 K)
      (originalOmegaCoefficientModule C E a ⊗[Γ(E.D, ⊤)]
        originalOmegaCoefficientModule C E a) := by
  haveI : Module.Finite (𝓞 K)
      (originalOmegaSquaredCoefficientModule C E a) :=
    originalOmegaSquaredCoefficient_finite C E a
  exact Module.Finite.equiv
    ((originalOmegaCoefficientMultiplication C E a).symm.restrictScalars (𝓞 K))

/-- The same actual B-balanced original coefficient tensor is
PROJECTIVE over the Dedekind base. This follows from the genuine
omega-squared geometric H0 and the actual multiplication equivalence,
so it retains the torsion-free lattice needed for subsequent
height-one localization and top exterior descent. -/
theorem originalOmegaTensorCoefficient_projective :
    Module.Projective (𝓞 K)
      (originalOmegaCoefficientModule C E a ⊗[Γ(E.D, ⊤)]
        originalOmegaCoefficientModule C E a) := by
  haveI : Module.Projective (𝓞 K)
      (originalOmegaSquaredCoefficientModule C E a) :=
    originalOmegaSquaredCoefficient_projective C E a
  exact Module.Projective.of_equiv
    ((originalOmegaCoefficientMultiplication C E a).symm.restrictScalars (𝓞 K))

end ArithCoh.Mumford.OriginalS6Divisor
