import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalChart
import RequestProject.Archimedean.ThetaFamily.OriginalOpenCartesianIdeal

/-!
# The original global diagonal ideal on its actual tensor chart

The constructed cartesian square supplies the genuine module-sheaf
comparison, including its literal original inclusion triangle. No ideal
comparison or frame is an input to these two specialized declarations.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "f" => complexFibreMap C σ

/-- The actual global diagonal ideal restricts to the constructed actual
tensor-diagonal ideal, through its genuine cartesian open chart. -/
def originalDiagonalChartIdealIso :
    ((oneGraphSection f).ker.toModules).restrict
        (tensorToOneGraph C σ hSmooth p) ≅
      (tensorDiagonal C σ hSmooth p).ker.toModules := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact originalOpenCartesianIdealIso (oneGraphSection f)
    (tensorDiagonal C σ hSmooth p) (d).isAffineOpen.fromSpec
    (tensorToOneGraph C σ hSmooth p)
    (tensorDiagonal_oneGraph_isPullback C σ hSmooth p)

/-- The diagonal restriction comparison preserves the original ideal
inclusion, using the same restriction-unit map as the actual sheaf. -/
theorem originalDiagonalChartIdealIso_inclusion :
    (originalDiagonalChartIdealIso C σ hSmooth p).hom ≫
        (tensorDiagonal C σ hSmooth p).ker.toModulesι =
      (Scheme.Modules.restrictFunctor (tensorToOneGraph C σ hSmooth p)).map
          (oneGraphSection f).ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso (tensorToOneGraph C σ hSmooth p)).hom := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact originalOpenCartesianIdealIso_inclusion (oneGraphSection f)
    (tensorDiagonal C σ hSmooth p) (d).isAffineOpen.fromSpec
    (tensorToOneGraph C σ hSmooth p)
    (tensorDiagonal_oneGraph_isPullback C σ hSmooth p)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
