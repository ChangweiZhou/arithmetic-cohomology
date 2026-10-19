import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalInnerFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalOuterFrame

/-!
# The actual global family transition coordinate

The coordinate is extracted from the canonical outer section in the actual
inner frame of dual(I_delta) tensor first^*I_p. Its product with the original
fixed inclusion is the original moving inclusion. No transition scalar or
comparison between independently chosen divisor models is supplied.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "T" => tensorScheme C σ hSmooth p
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
local notation "J" => Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ))
local notation "F" => Functor.obj (Scheme.Modules.pullback
  (oneGraphFirst (complexFibreMap C σ)))
    (Scheme.IdealSheafData.toModules (Scheme.Hom.ker p.val))
local notation "N" => originalDivisorGlobalFamily C σ p

/-- The literal inner coordinate of the actual canonical global outer section. -/
def originalGlobalDivisorCoordinate (W : (T).Opens) (τ : Γ(I, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(Y, originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
      originalGlobalDivisorOuterOpen C σ p) :=
  (originalSectionCoordinates (originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ)
    (originalGlobalDivisorInnerFrame_isFrame C σ hSmooth p W τ hτ)).e
      (originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
        originalGlobalDivisorOuterOpen C σ p) inf_le_left
      ((N).presheaf.map (homOfLE (show
        originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
          originalGlobalDivisorOuterOpen C σ p ≤ originalGlobalDivisorOuterOpen C σ p
            from inf_le_right)).op (originalGlobalDivisorOuterSection C σ p))

/-- The transition has the moving-over-fixed orientation on the actual
scheme overlap, with both coefficients from their original inclusions. -/
theorem originalGlobalDivisorCoordinate_mul_fixedEquation
    (W : (T).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    originalGlobalDivisorCoordinate C σ hSmooth p W τ hτ *
      (Y).presheaf.map (homOfLE (show
        originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
          originalGlobalDivisorOuterOpen C σ p ≤
            originalGlobalDivisorInnerOpen C σ hSmooth p W from inf_le_left)).op
        ((originalPulledInclusion (oneGraphFirst (complexFibreMap C σ))
          p.val.ker.toModulesι).app (originalGlobalDivisorInnerOpen C σ hSmooth p W)
          (originalGlobalFixedFrame C σ hSmooth p W τ hτ)) =
      (Y).presheaf.map (homOfLE (show
        originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
          originalGlobalDivisorOuterOpen C σ p ≤
            originalGlobalDivisorInnerOpen C σ hSmooth p W from inf_le_left)).op
        ((J).toModulesι.app (originalGlobalDivisorInnerOpen C σ hSmooth p W)
          (originalGlobalMovingFrame C σ hSmooth p W τ)) := by
  let U := originalGlobalDivisorInnerOpen C σ hSmooth p W
  let O := originalGlobalDivisorOuterOpen C σ p
  let V : (Y).Opens := U ⊓ O
  have hVU : V ≤ U := inf_le_left
  have hVO : V ≤ O := inf_le_right
  let s := originalGlobalMovingFrame C σ hSmooth p W τ
  let t := originalGlobalFixedFrame C σ hSmooth p W τ hτ
  have hs := originalGlobalMovingFrame_isFrame C σ hSmooth p W τ hτ
  have ht := originalGlobalFixedFrame_isFrame C σ hSmooth p W τ hτ
  let j := originalPulledInclusion (oneGraphFirst (complexFibreMap C σ))
    p.val.ker.toModulesι
  let f : Γ(F, V) := (F).presheaf.map (homOfLE hVO).op
    (originalGlobalDivisorOuterFixed C σ p)
  let c : Γ(Y, V) := (originalSectionCoordinates t ht).e V hVU f
  have hf : f = c • (F).presheaf.map (homOfLE hVU).op t :=
    ((Scheme.Modules.frameSectionsEquiv t ht
      (Over.mk (homOfLE hVU))).apply_symm_apply f).symm
  have hn := ConcreteCategory.congr_hom
    (j.mapPresheaf.naturality (homOfLE hVU).op) t
  change j.app V ((F).presheaf.map (homOfLE hVU).op t) =
    (Y).presheaf.map (homOfLE hVU).op (j.app U t) at hn
  have hc : c * ((Y).presheaf.map (homOfLE hVU).op (j.app U t)) =
      (1 : Γ(Y, V)) := by
    have hi := originalGlobalDivisorOuterFixed_restrict_inclusion C σ p V hVO
    change j.app V f = (1 : Γ(Y, V)) at hi
    rw [hf, Scheme.Modules.Hom.app_smul, hn] at hi
    exact hi
  have ho : (N).presheaf.map (homOfLE hVO).op
      (originalGlobalDivisorOuterSection C σ p) =
      ((Y).presheaf.map (homOfLE hVU).op ((J).toModulesι.app U s) * c) •
        (N).presheaf.map (homOfLE hVU).op
          (originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ) := by
    rw [originalGlobalDivisorOuterSection_restrict]
    change sheafTensorSection (Scheme.Modules.dual (J).toModules) F V
        (originalModuleHomSection (J).toModulesι V ⊗ₜ[Γ(Y, V)] f) =
      _ • (sheafTensor (Scheme.Modules.dual (J).toModules) F).presheaf.map
        (homOfLE hVU).op
        (sheafTensorSection (Scheme.Modules.dual (J).toModules) F U
          (Scheme.Modules.dualFrame s hs ⊗ₜ[Γ(Y, U)] t))
    rw [originalTensorSection_restrict,
      originalMorphismDualSection_eq_smul_restrict (J).toModulesι s hs hVU,
      hf, TensorProduct.smul_tmul_smul, map_smul]
  have hk : originalGlobalDivisorCoordinate C σ hSmooth p W τ hτ =
      (Y).presheaf.map (homOfLE hVU).op ((J).toModulesι.app U s) * c := by
    change (originalSectionCoordinates
      (originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ)
      (originalGlobalDivisorInnerFrame_isFrame C σ hSmooth p W τ hτ)).e V hVU
        ((N).presheaf.map (homOfLE hVO).op (originalGlobalDivisorOuterSection C σ p)) = _
    rw [ho, map_smul, originalSectionCoordinates_frame, smul_eq_mul, mul_one]
  change originalGlobalDivisorCoordinate C σ hSmooth p W τ hτ *
    (Y).presheaf.map (homOfLE hVU).op (j.app U t) =
      (Y).presheaf.map (homOfLE hVU).op ((J).toModulesι.app U s)
  rw [hk, mul_assoc, hc, mul_one]

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
