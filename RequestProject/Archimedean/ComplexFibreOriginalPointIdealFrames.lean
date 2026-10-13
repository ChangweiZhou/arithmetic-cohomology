import RequestProject.Archimedean.SmoothSectionIdealFrames
import RequestProject.Archimedean.AlgebraicFibres

/-!
# Actual global Cartier frames of an original complex point

Original smoothness in relative dimension one and the literal point-section
equation produce regular local generators on the entire original complex
fibre. The retained regular-equation frame construction then supplies genuine
module-sheaf frames for the actual point ideal, without a supplied Cartier
or invertibility premise.

The comparison with the adjunction-kernel twist of an arbitrary line remains
a separate map-level attachment.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual global point ideal is invertible, derived from the original
smooth curve and its original section, on and away from the support. -/
theorem complexFibreOriginalPointIdeal_isInvertible
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) : p.val.ker.IsInvertible := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact smoothCurveSection_idealIsInvertible (complexFibreMap C σ) p.val p.property

/-- Genuine local sheaf-module frames of the original global point ideal. -/
theorem complexFibreOriginalPointIdeal_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) : LocallyRankOne p.val.ker.toModules :=
  invertibleIdeal_toModules_locallyRankOne p.val.ker
    (complexFibreOriginalPointIdeal_isInvertible C σ hSmooth p)

end ArithCoh.Archimedean
