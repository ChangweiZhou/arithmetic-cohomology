import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorOuterOpen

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
local notation "Y" => Scheme.Opens.toScheme (divisorInnerOpen C σ hSmooth p W)

/-- The outer section uses the original inclusion in the dual and the
normalized inverse of the fixed inclusion on its genuine unit open. -/
def movingDivisorOuterFrame :
    Γ(movingDivisorLine C σ hSmooth p W, divisorOuterOpen C σ hSmooth p W τ hτ) :=
  originalDivisorOuterSection (divisorMovingInclusion C σ hSmooth p W)
    (divisorFixedFrame C σ hSmooth p W τ hτ) _ (divisorFixedUnit C σ hSmooth p W τ hτ)

theorem movingDivisorOuterFrame_isFrame :
    Scheme.Modules.IsFrameOn (movingDivisorOuterFrame C σ hSmooth p W τ hτ)
      (divisorOuterOpen C σ hSmooth p W τ hτ) := by
  exact originalDivisorOuterSection_isFrame
    (divisorMovingInclusion C σ hSmooth p W)
    (divisorMovingFrame C σ hSmooth p W τ hτ)
    (originalFramedPullbackSection_isFrame (divisorMovingMap C σ hSmooth p W) _)
    (divisorFixedFrame C σ hSmooth p W τ hτ)
    (originalFramedPullbackSection_isFrame (divisorFixedMap C σ hSmooth p W) _)
    _ (divisorMovingUnit C σ hSmooth p W τ hτ)
    (divisorFixedUnit C σ hSmooth p W τ hτ)
    (originalEquationUnit_val _ _ inf_le_left).symm

/-- Literal transition of the two actual section frames. -/
def movingDivisorTransition : Γ(Y, divisorOuterOpen C σ hSmooth p W τ hτ) :=
  lineTransition
    (originalSectionCoordinates (movingDivisorInnerFrame C σ hSmooth p W τ hτ)
      (movingDivisorInnerFrame_isFrame C σ hSmooth p W τ hτ))
    (originalSectionCoordinates (movingDivisorOuterFrame C σ hSmooth p W τ hτ)
      (movingDivisorOuterFrame_isFrame C σ hSmooth p W τ hτ)) _ le_top le_rfl

/-- The actual inner coordinate of the canonical outer frame is h/h0. -/
theorem movingDivisorTransition_eq :
    movingDivisorTransition C σ hSmooth p W τ hτ =
      (Units.val (divisorMovingUnit C σ hSmooth p W τ hτ) : Γ(Y, divisorOuterOpen C σ hSmooth p W τ hτ)) *
        (Units.val ((divisorFixedUnit C σ hSmooth p W τ hτ)⁻¹) :
          Γ(Y, divisorOuterOpen C σ hSmooth p W τ hτ)) := by
  exact originalDivisorLineTransition
    (divisorMovingInclusion C σ hSmooth p W)
    (divisorMovingFrame C σ hSmooth p W τ hτ)
    (originalFramedPullbackSection_isFrame (divisorMovingMap C σ hSmooth p W) _)
    (divisorFixedFrame C σ hSmooth p W τ hτ)
    (originalFramedPullbackSection_isFrame (divisorFixedMap C σ hSmooth p W) _)
    _ (divisorMovingUnit C σ hSmooth p W τ hτ)
    (divisorFixedUnit C σ hSmooth p W τ hτ)
    (originalEquationUnit_val _ _ inf_le_left).symm

/-- The fixed outer factor maps to the literal section one under its original inclusion. -/
theorem movingDivisorOuterFrame_fixedNormalization :
    (divisorFixedInclusion C σ hSmooth p W).app
      (divisorOuterOpen C σ hSmooth p W τ hτ)
      ((Units.val ((divisorFixedUnit C σ hSmooth p W τ hτ)⁻¹) :
          Γ(Y, divisorOuterOpen C σ hSmooth p W τ hτ)) •
        ((Scheme.Modules.pullback (divisorFixedMap C σ hSmooth p W)).obj
          ((I).toModules.restrict W.ι)).presheaf.map
          (homOfLE (show divisorOuterOpen C σ hSmooth p W τ hτ ≤ ⊤ from le_top)).op
          (divisorFixedFrame C σ hSmooth p W τ hτ)) =
      (1 : Γ(Y, divisorOuterOpen C σ hSmooth p W τ hτ)) := by
  exact originalDivisorFixedSection_inclusion
    (divisorFixedInclusion C σ hSmooth p W)
    (divisorFixedFrame C σ hSmooth p W τ hτ) _
    (divisorFixedUnit C σ hSmooth p W τ hτ)
    (originalEquationUnit_val _ _ inf_le_right).symm

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
