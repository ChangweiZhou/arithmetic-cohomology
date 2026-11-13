import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorCoefficients
import RequestProject.Archimedean.ThetaFamily.OriginalEquationPairOpen

/-! Actual inner/outer frames of the original moving-divisor dual/tensor line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
variable (W : (tensorScheme C σ hSmooth p).Opens)
  (τ : Γ((Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)).toModules, W))
  (hτ : Scheme.Modules.IsFrameOn τ W)
local notation "Y" => @Scheme.Opens.toScheme X (divisorInnerOpen C σ hSmooth p W)

/-- The actual complement of both original Cartier equations. -/
def divisorOuterOpen :=
  @originalEquationPairOpen Y
    (divisorMovingCoefficient C σ hSmooth p W τ hτ)
    (divisorFixedCoefficient C σ hSmooth p W τ hτ)

def divisorMovingUnit :=
  @originalEquationPairLeftUnit Y
    (divisorMovingCoefficient C σ hSmooth p W τ hτ)
    (divisorFixedCoefficient C σ hSmooth p W τ hτ)

def divisorFixedUnit :=
  @originalEquationPairRightUnit Y
    (divisorMovingCoefficient C σ hSmooth p W τ hτ)
    (divisorFixedCoefficient C σ hSmooth p W τ hτ)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
