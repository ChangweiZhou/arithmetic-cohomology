import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalDiagonalFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorDirectFixedFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalFactors
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalPoint

/-!
# One actual inner frame of the global diagonal-minus-fixed family

Both factors are sections of the original global module sheaves on the
genuine self-product. The moving section is the inclusion-normalized global
diagonal frame, restricted to the common open. The fixed section is the
actual first-projection pullback of the accepted original zero-parameter
point frame, restricted to the intersection of the two frame domains.
One constructed tensor frame and one product disk supply the final frame.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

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
local notation "J" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ)))
local notation "F" => Functor.obj (Scheme.Modules.pullback
  (oneGraphFirst (complexFibreMap C σ)))
    (Scheme.IdealSheafData.toModules (Scheme.Hom.ker p.val))

/-- The intersection of the two genuine global frame domains. -/
def originalGlobalDivisorInnerOpen (W : (T).Opens) : (Y).Opens :=
  (tensorToOneGraph C σ hSmooth p ''ᵁ W) ⊓ directFixedFrameOpen C σ hSmooth p W

theorem originalGlobalDivisorInnerOpen_le (W : (T).Opens) :
    originalGlobalDivisorInnerOpen C σ hSmooth p W ≤
      tensorToOneGraph C σ hSmooth p ''ᵁ W := inf_le_left

theorem originalGlobalDivisorInnerOpen_le_fixed (W : (T).Opens) :
    originalGlobalDivisorInnerOpen C σ hSmooth p W ≤
      directFixedFrameOpen C σ hSmooth p W := inf_le_right

private theorem originalInner_zero_mem : (0 : ℂ) ∈ (d).chart.target := by
  rw [← (d).map_center]
  exact (d).chart.map_source (d).mem_source

/-- The moving ideal section remains in the original global diagonal ideal. -/
def originalGlobalMovingFrame (W : (T).Opens) (τ : Γ(I, W)) :
    Γ(J, originalGlobalDivisorInnerOpen C σ hSmooth p W) :=
  (J).presheaf.map
    (homOfLE (originalGlobalDivisorInnerOpen_le C σ hSmooth p W)).op
    (originalGlobalDiagonalFrame C σ hSmooth p W τ)

theorem originalGlobalMovingFrame_isFrame (W : (T).Opens) (τ : Γ(I, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (originalGlobalMovingFrame C σ hSmooth p W τ)
      (originalGlobalDivisorInnerOpen C σ hSmooth p W) :=
  ((originalGlobalDiagonalFrame_isFrame C σ hSmooth p W τ hτ).map
    (homOfLE (originalGlobalDivisorInnerOpen_le C σ hSmooth p W))).mono
      (originalGlobalDivisorInnerOpen_le C σ hSmooth p W)

/-- Restrict the directly pulled original fixed-point frame to the common domain. -/
def originalGlobalFixedFrame (W : (T).Opens) (τ : Γ(I, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(F, originalGlobalDivisorInnerOpen C σ hSmooth p W) :=
  (F).presheaf.map
    (homOfLE (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W)).op
    (directFixedFrame C σ hSmooth p (originalInner_zero_mem C σ hSmooth p) W τ hτ)

theorem originalGlobalFixedFrame_isFrame (W : (T).Opens) (τ : Γ(I, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (originalGlobalFixedFrame C σ hSmooth p W τ hτ)
      (originalGlobalDivisorInnerOpen C σ hSmooth p W) :=
  ((directFixedFrame_isFrame C σ hSmooth p (originalInner_zero_mem C σ hSmooth p)
      W τ hτ).map
    (homOfLE (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W))).mono
      (originalGlobalDivisorInnerOpen_le_fixed C σ hSmooth p W)

/-- The literal tensor of these actual global factors is the inner section
of the original global diagonal-minus-fixed family. -/
def originalGlobalDivisorInnerFrame (W : (T).Opens) (τ : Γ(I, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(originalDivisorGlobalFamily C σ p,
      originalGlobalDivisorInnerOpen C σ hSmooth p W) :=
  sheafTensorSection (Scheme.Modules.dual J) F
    (originalGlobalDivisorInnerOpen C σ hSmooth p W)
    (Scheme.Modules.dualFrame (originalGlobalMovingFrame C σ hSmooth p W τ)
      (originalGlobalMovingFrame_isFrame C σ hSmooth p W τ hτ) ⊗ₜ[
        Γ(Y, originalGlobalDivisorInnerOpen C σ hSmooth p W)]
      originalGlobalFixedFrame C σ hSmooth p W τ hτ)

theorem originalGlobalDivisorInnerFrame_isFrame (W : (T).Opens) (τ : Γ(I, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ)
      (originalGlobalDivisorInnerOpen C σ hSmooth p W) :=
  originalTensorFrame_isFrameOn
    (originalGlobalMovingDual_locallyRankOne C σ hSmooth)
    (originalGlobalFixedFactor_locallyRankOne C σ hSmooth p)
    _ _ (Scheme.Modules.isFrameOn_dualFrame _
      (originalGlobalMovingFrame_isFrame C σ hSmooth p W τ hτ))
    (originalGlobalFixedFrame_isFrame C σ hSmooth p W τ hτ)

/-- The actual pair point lies in this same global inner open whenever its
literal tensor point lies in the already constructed common inner open. -/
theorem originalPairPoint_mem_globalDivisorInnerOpen (W : (T).Opens) (w : ℂ × ℂ)
    (hw : productPoint C σ hSmooth p w default ∈ divisorInnerOpen C σ hSmooth p W) :
    originalDivisorPairPoint C σ (originalChartPoint C σ hSmooth p w.1)
      (originalChartPoint C σ hSmooth p w.2) default ∈
        originalGlobalDivisorInnerOpen C σ hSmooth p W := by
  have hm : tensorToOneGraph C σ hSmooth p (productPoint C σ hSmooth p w default) =
      originalDivisorPairPoint C σ (originalChartPoint C σ hSmooth p w.1)
        (originalChartPoint C σ hSmooth p w.2) default := by
    rw [← Scheme.Hom.comp_apply, productPoint_toOneGraph]
  have hzero : productPoint C σ hSmooth p (w.1, 0) default ∈ W := by
    have hh := hw.2
    change parameterReset C σ hSmooth p 0 (productPoint C σ hSmooth p w default) ∈ W at hh
    rw [← Scheme.Hom.comp_apply, productPoint_parameterReset] at hh
    exact hh
  have hx := originalChartPoint_mem_globalFrameOpen C σ hSmooth p 0 w.1 W
    ((evaluationSpec_mem_pointIdealFrameOpen C σ hSmooth p w.1 0 W).mpr hzero)
  exact ⟨⟨productPoint C σ hSmooth p w default, hw.1, hm⟩,
    directFixedFrameOpen_mem C σ hSmooth p W
      (originalChartPoint C σ hSmooth p w.1) (originalChartPoint C σ hSmooth p w.2)
      ⟨hx, hx⟩⟩

/-- One actual tensor generator constructs a global family frame and a
uniform product disk. No frame or comparison is a final hypothesis. -/
theorem exists_originalGlobalDivisor_innerFrame :
    ∃ (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
      (τ : Γ(I, (T).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
      (r : ℝ),
      (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((T).basicOpen v) τ =
        coordinateFrameSection C σ hSmooth p b v ∧
      0 < r ∧ ball (0 : ℂ) r ⊆ (d).chart.target ∧
      Scheme.Modules.IsFrameOn
        (originalGlobalDivisorInnerFrame C σ hSmooth p ((T).basicOpen v) τ hτ)
        (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v)) ∧
      ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
        originalDivisorPairPoint C σ (originalChartPoint C σ hSmooth p w.1)
          (originalChartPoint C σ hSmooth p w.2) default ∈
            originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) := by
  obtain ⟨b, v, _, τ, hτ, hι, r, hr, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  have hsub : ball (0 : ℂ) r ⊆ (d).chart.target := by
    intro z hz
    exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r from
      ⟨hz, mem_ball_self hr⟩)).1.1
  refine ⟨b, v, τ, hτ, r, hι, hr, hsub,
    originalGlobalDivisorInnerFrame_isFrame C σ hSmooth p _ τ hτ, ?_⟩
  intro w hw
  exact originalPairPoint_mem_globalDivisorInnerOpen C σ hSmooth p _ w
    (productDisk_mem_frame_and_reset C σ hSmooth p b v r hr hmem w hw)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
