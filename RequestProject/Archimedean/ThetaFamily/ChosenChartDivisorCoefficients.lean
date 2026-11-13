import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorLine
import RequestProject.Archimedean.ThetaFamily.OriginalRestrictedEquation

/-! Literal moving and fixed Cartier equations in the actual pulled frames. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)

/-- The moving factor's original ideal inclusion after actual pullback. -/
def divisorMovingInclusion (W : (X).Opens) :=
  originalPulledInclusion (divisorMovingMap C σ hSmooth p W)
    (divisorRestrictedInclusion C σ hSmooth p W)

/-- The fixed factor's original ideal inclusion after the reset pullback. -/
def divisorFixedInclusion (W : (X).Opens) :=
  originalPulledInclusion (divisorFixedMap C σ hSmooth p W)
    (divisorRestrictedInclusion C σ hSmooth p W)

def divisorMovingFrame (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :=
  originalFramedPullbackSection (divisorMovingMap C σ hSmooth p W)
    (sectionFrameRestrictionUnitIso (I).toModules W τ hτ)

def divisorFixedFrame (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :=
  originalFramedPullbackSection (divisorFixedMap C σ hSmooth p W)
    (sectionFrameRestrictionUnitIso (I).toModules W τ hτ)

/-- The scalar is obtained from the actual moving inclusion, not prescribed. -/
def divisorMovingCoefficient (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ((divisorInnerOpen C σ hSmooth p W).toScheme, ⊤) :=
  (divisorMovingInclusion C σ hSmooth p W).app ⊤
    (divisorMovingFrame C σ hSmooth p W τ hτ)

def divisorFixedCoefficient (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ((divisorInnerOpen C σ hSmooth p W).toScheme, ⊤) :=
  (divisorFixedInclusion C σ hSmooth p W).app ⊤
    (divisorFixedFrame C σ hSmooth p W τ hτ)

theorem divisorMovingCoefficient_eq (W : (X).Opens)
    (τ : Γ((I).toModules, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (H : Γ(X, ⊤))
    (hH : (I).toModulesι.app W τ =
      (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op H) :
    divisorMovingCoefficient C σ hSmooth p W τ hτ =
      (divisorMovingMap C σ hSmooth p W).appTop (W.ι.appTop H) :=
  originalPulledInclusion_globalEquation (I).toModulesι W τ hτ H hH
    (divisorMovingMap C σ hSmooth p W)

theorem divisorFixedCoefficient_eq (W : (X).Opens)
    (τ : Γ((I).toModules, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (H : Γ(X, ⊤))
    (hH : (I).toModulesι.app W τ =
      (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op H) :
    divisorFixedCoefficient C σ hSmooth p W τ hτ =
      (divisorFixedMap C σ hSmooth p W).appTop (W.ι.appTop H) :=
  originalPulledInclusion_globalEquation (I).toModulesι W τ hτ H hH
    (divisorFixedMap C σ hSmooth p W)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
