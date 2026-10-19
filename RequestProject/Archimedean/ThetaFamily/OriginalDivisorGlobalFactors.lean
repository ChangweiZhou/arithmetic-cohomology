import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalChart
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorOuterFrame

/-!
# The two original line factors of the global divisor family

The diagonal is a section of the actual smooth base-change curve. Its ideal
is therefore invertible. These are the two rank-one facts consumed when the
actual moving and fixed frames are tensored on the global self-product.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

include hSmooth

/-- Invertibility is derived from the actual smooth diagonal section. -/
theorem originalGlobalDiagonalIdeal_isInvertible :
    (oneGraphSection (complexFibreMap C σ)).ker.IsInvertible := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (oneGraphProjection (complexFibreMap C σ)) :=
    MorphismProperty.pullback_snd _ _
      (complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth)
  exact smoothCurveSection_idealIsInvertible
    (oneGraphProjection (complexFibreMap C σ))
    (oneGraphSection (complexFibreMap C σ))
    (oneGraphSection_projection (complexFibreMap C σ))

/-- The actual moving dual has local frames from regular diagonal equations. -/
theorem originalGlobalMovingDual_locallyRankOne :
    LocallyRankOne
      (Scheme.Modules.dual (oneGraphSection (complexFibreMap C σ)).ker.toModules) :=
  originalInvertibleIdealDual_locallyRankOne _
    (originalGlobalDiagonalIdeal_isInvertible C σ hSmooth)

/-- The fixed factor is the actual first-projection pullback of the original
point ideal, with its inherited module and scalar structures. -/
theorem originalGlobalFixedFactor_locallyRankOne (p : ComplexRationalPoint C σ) :
    LocallyRankOne
      ((Scheme.Modules.pullback (oneGraphFirst (complexFibreMap C σ))).obj
        p.val.ker.toModules) :=
  pullback_locallyRankOne (oneGraphFirst (complexFibreMap C σ)) _
    (originalComplexPointIdeal_locallyRankOne C σ hSmooth p)

end ArithCoh.Archimedean.ThetaFamily
