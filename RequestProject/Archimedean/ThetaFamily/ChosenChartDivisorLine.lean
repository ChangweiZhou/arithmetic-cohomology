import RequestProject.Archimedean.ThetaFamily.ChosenChartParameterReset
import RequestProject.Archimedean.ThetaFamily.OriginalFramedInclusion
import RequestProject.Archimedean.ThetaFamily.OriginalTensorGlobalFrames

/-! The actual local moving-divisor line: the dual of the moving diagonal
ideal factor tensor the reset pullback of the fixed diagonal ideal factor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "X" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "r" => parameterReset C σ hSmooth p 0

/-- Both original divisor factors are defined on this common inner open. -/
def divisorInnerOpen (W : (X).Opens) : (X).Opens := W ⊓ r ⁻¹ᵁ W

def divisorMovingMap (W : (X).Opens) :
    (divisorInnerOpen C σ hSmooth p W).toScheme ⟶ W.toScheme :=
  (X).homOfLE inf_le_left

def divisorFixedMap (W : (X).Opens) :
    (divisorInnerOpen C σ hSmooth p W).toScheme ⟶ W.toScheme :=
  (X).homOfLE inf_le_right ≫ (r ∣_ W)

theorem divisorMovingMap_ι (W : (X).Opens) :
    divisorMovingMap C σ hSmooth p W ≫ W.ι =
      (divisorInnerOpen C σ hSmooth p W).ι :=
  (X).homOfLE_ι inf_le_left

theorem divisorFixedMap_ι (W : (X).Opens) :
    divisorFixedMap C σ hSmooth p W ≫ W.ι =
      (divisorInnerOpen C σ hSmooth p W).ι ≫ r := by
  dsimp only [divisorFixedMap]
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]

/-- The original ideal inclusion, restricted to its genuine affine frame open. -/
def divisorRestrictedInclusion (W : (X).Opens) :
    (I).toModules.restrict W.ι ⟶ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor W.ι).map (I).toModulesι ≫
    (Scheme.Modules.restrictUnitIso W.ι).hom

/-- The local family O(q-q0), retaining both actual ideal factors. -/
def movingDivisorLine (W : (X).Opens) :
    (divisorInnerOpen C σ hSmooth p W).toScheme.Modules :=
  sheafTensor
    (Scheme.Modules.dual ((Scheme.Modules.pullback
      (divisorMovingMap C σ hSmooth p W)).obj ((I).toModules.restrict W.ι)))
    ((Scheme.Modules.pullback (divisorFixedMap C σ hSmooth p W)).obj
      ((I).toModules.restrict W.ι))

def movingDivisorInnerFrame (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) : Γ(movingDivisorLine C σ hSmooth p W, ⊤) :=
  let e := sectionFrameRestrictionUnitIso (I).toModules W τ hτ
  let s := originalFramedPullbackSection (divisorMovingMap C σ hSmooth p W) e
  let t := originalFramedPullbackSection (divisorFixedMap C σ hSmooth p W) e
  sheafTensorSection _ _ ⊤
    (Scheme.Modules.dualFrame s
      (originalFramedPullbackSection_isFrame (divisorMovingMap C σ hSmooth p W) e)
      ⊗ₜ[Γ((divisorInnerOpen C σ hSmooth p W).toScheme, ⊤)] t)

/-- The actual dual/tensor construction gives a genuine frame. -/
theorem movingDivisorInnerFrame_isFrame (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (movingDivisorInnerFrame C σ hSmooth p W τ hτ) ⊤ := by
  exact originalTensorFrame_isFrame _ _
    (Scheme.Modules.isFrameOn_dualFrame _
      (originalFramedPullbackSection_isFrame (divisorMovingMap C σ hSmooth p W) _))
    (originalFramedPullbackSection_isFrame (divisorFixedMap C σ hSmooth p W) _)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
