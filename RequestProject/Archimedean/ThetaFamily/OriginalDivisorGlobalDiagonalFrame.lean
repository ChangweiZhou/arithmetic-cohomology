import RequestProject.Archimedean.ThetaFamily.OriginalDivisorDiagonalIdeal
import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalModuleFrame

/-!
# The original global diagonal frame with its original inclusion

The existing tensor-diagonal frame is transported through the constructed
cartesian ideal comparison. Its section is on the actual image open of the
global self-product. The inclusion coefficient is retained through the
original open-immersion appIso. The subsequent uniform family receiver
constructs the input tensor frame using tensorDiagonal_exists_moduleFrame.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

theorem originalGlobalFrame_isFrameOn_image {T Z : Scheme.{0}}
    (j : T ⟶ Z) [IsOpenImmersion j] (F : Z.Modules) (U : T.Opens)
    (s : Γ(F.restrict j, U)) (hs : Scheme.Modules.IsFrameOn s U) :
    Scheme.Modules.IsFrameOn (show Γ(F, j ''ᵁ U) from s) (j ''ᵁ U) := by
  have himage (V : T.Opens) (hV : V ≤ U) :
      Function.Bijective (fun c : Γ(Z, j ''ᵁ V) =>
        c • F.presheaf.map (homOfLE (j.image_mono hV)).op s) := by
    have hfun : (fun c : Γ(Z, j ''ᵁ V) =>
        c • F.presheaf.map (homOfLE (j.image_mono hV)).op s) =
      (fun c : Γ(T, V) =>
        c • (F.restrict j).presheaf.map (homOfLE hV).op s) ∘ (j.appIso V).hom := by
      funext c
      change c • F.presheaf.map (homOfLE (j.image_mono hV)).op s =
        (j.appIso V).inv ((j.appIso V).hom c) •
          F.presheaf.map (homOfLE (j.image_mono hV)).op s
      have hc : (j.appIso V).inv ((j.appIso V).hom c) = c :=
        congrArg (fun f : Γ(Z, j ''ᵁ V) ⟶ Γ(Z, j ''ᵁ V) => f.hom c)
          (j.appIso V).hom_inv_id
      rw [hc]
    rw [hfun]
    exact (hs hV hV).comp (ConcreteCategory.bijective_of_isIso (j.appIso V).hom)
  intro V hV _
  have hpre : j ⁻¹ᵁ V ≤ U := by
    simpa only [j.preimage_image_eq] using j.preimage_mono hV
  have hVrange : V ≤ j.opensRange := hV.trans (j.image_le_opensRange U)
  have he : j ''ᵁ j ⁻¹ᵁ V = V := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hVrange]
  obtain ⟨V', hV', rfl⟩ :
      ∃ V' : T.Opens, V' ≤ U ∧ j ''ᵁ V' = V := ⟨j ⁻¹ᵁ V, hpre, he⟩
  exact himage V' hV'

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "X" => tensorScheme C σ hSmooth p
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "J" => Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ))
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)

/-- The same section under the actual inverse ideal comparison, over its
actual image open in the global self-product. -/
def originalGlobalDiagonalFrame (W : (X).Opens) (τ : Γ((I).toModules, W)) :
    Γ((J).toModules, tensorToOneGraph C σ hSmooth p ''ᵁ W) :=
  (originalDiagonalChartIdealIso C σ hSmooth p).inv.app W τ

/-- The transported section is a genuine original global ideal frame. -/
theorem originalGlobalDiagonalFrame_isFrame (W : (X).Opens)
    (τ : Γ((I).toModules, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (originalGlobalDiagonalFrame C σ hSmooth p W τ)
      (tensorToOneGraph C σ hSmooth p ''ᵁ W) :=
  originalGlobalFrame_isFrameOn_image (tensorToOneGraph C σ hSmooth p)
    (J).toModules W _
    (Scheme.Modules.IsFrameOn.map_iso hτ
      (originalDiagonalChartIdealIso C σ hSmooth p).symm)

/-- The original global ideal inclusion has exactly the original tensor
coefficient through the same open-immersion section map. -/
theorem originalGlobalDiagonalFrame_inclusion (W : (X).Opens)
    (τ : Γ((I).toModules, W)) :
    ((tensorToOneGraph C σ hSmooth p).appIso W).hom
      ((J).toModulesι.app (tensorToOneGraph C σ hSmooth p ''ᵁ W)
        (originalGlobalDiagonalFrame C σ hSmooth p W τ)) =
      (I).toModulesι.app W τ := by
  let e := originalDiagonalChartIdealIso C σ hSmooth p
  have he : e.inv ≫
      (Scheme.Modules.restrictFunctor (tensorToOneGraph C σ hSmooth p)).map
        (J).toModulesι ≫
      (Scheme.Modules.restrictUnitIso (tensorToOneGraph C σ hSmooth p)).hom =
      (I).toModulesι := by
    rw [← originalDiagonalChartIdealIso_inclusion C σ hSmooth p]
    change e.inv ≫ e.hom ≫ (I).toModulesι = _
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  exact congrArg (fun k => k.app W τ) he

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
