import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalInnerFrame

/-!
# Literal inclusion coefficients of the global family inner frame

The fixed coefficient is transported through the proved inclusion triangle,
without expanding either independently constructed frame. The moving
coefficient uses restriction naturality of the same global diagonal frame.
These equalities are consumed by evaluation at the actual product point.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
local notation "J" => Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ))

/-- Restriction of the literal pulled fixed inclusion retains the same
zero-frame scalar on the original curve. -/
theorem originalGlobalFixedFrame_inclusion (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    (originalPulledInclusion (oneGraphFirst (complexFibreMap C σ))
      p.val.ker.toModulesι).app (originalGlobalDivisorInnerOpen C σ hSmooth p W)
        (originalGlobalFixedFrame C σ hSmooth p W τ hτ) =
      (Y).presheaf.map
        (homOfLE (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W)).op
        ((oneGraphFirst (complexFibreMap C σ)).appLE
          (directFixedBaseOpen C σ hSmooth p W)
          (directFixedFrameOpen C σ hSmooth p W) (directFixedFrameOpen_le C σ hSmooth p W)
          (p.val.ker.toModulesι.app (directFixedBaseOpen C σ hSmooth p W)
            (originalFixedCommonFrame C σ hSmooth p 0 h0 W τ hτ))) := by
  have hn := ConcreteCategory.congr_hom
    ((originalPulledInclusion (oneGraphFirst (complexFibreMap C σ))
      p.val.ker.toModulesι).mapPresheaf.naturality
        (homOfLE (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W)).op)
    (directFixedFrame C σ hSmooth p h0 W τ hτ)
  exact hn.trans (congrArg
    (fun c : Γ(Y, directFixedFrameOpen C σ hSmooth p W) =>
      (Y).presheaf.map
        (homOfLE (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W)).op c)
    (directFixedFrame_inclusion C σ hSmooth p h0 W τ hτ))

/-- Restricting the original moving frame retains the literal original
inclusion coefficient on the same image open. -/
theorem originalGlobalMovingFrame_inclusion (W : (T).Opens) (τ : Γ(I, W)) :
    (J).toModulesι.app (originalGlobalDivisorInnerOpen C σ hSmooth p W)
      (originalGlobalMovingFrame C σ hSmooth p W τ) =
      (Y).presheaf.map
        (homOfLE (originalGlobalDivisorInnerOpen_le C σ hSmooth p W)).op
        ((J).toModulesι.app (tensorToOneGraph C σ hSmooth p ''ᵁ W)
          (originalGlobalDiagonalFrame C σ hSmooth p W τ)) :=
  ConcreteCategory.congr_hom
    ((J).toModulesι.mapPresheaf.naturality
      (homOfLE (originalGlobalDivisorInnerOpen_le C σ hSmooth p W)).op)
    (originalGlobalDiagonalFrame C σ hSmooth p W τ)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
