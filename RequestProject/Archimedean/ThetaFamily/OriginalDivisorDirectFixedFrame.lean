import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdealUniformFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalDiagonalFrame
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalPoint

/-!
# The direct fixed frame of the original global divisor family

The fixed frame is pulled from the accepted original p-ideal frame at the
zero parameter along the actual first projection. Its ambient open is the
image of the top open of that preimage. The original pulled inclusion is
normalized by the actual scheme section map, with the zero-frame scalar
retained in its original section ring.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

/-- Transport the genuine pulled local frame while all carriers are opaque. -/
private def directFixedTransportedFrame {T Z : Scheme.{0}} (f : T ⟶ Z)
    (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(G.restrict (f ⁻¹ᵁ W).ι, ⊤) :=
  (pointIdealLocalTransport f M G e W).hom.app ⊤
    (originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
      (M := M.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ))

private theorem directFixedTransportedFrame_isFrame {T Z : Scheme.{0}} (f : T ⟶ Z)
    (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (X := (f ⁻¹ᵁ W).toScheme)
      (M := G.restrict (f ⁻¹ᵁ W).ι) (U := ⊤)
      (directFixedTransportedFrame f M G e W τ hτ) ⊤ :=
  Scheme.Modules.IsFrameOn.map_iso (X := (f ⁻¹ᵁ W).toScheme)
    (M := (Scheme.Modules.pullback (f ∣_ W)).obj (M.restrict W.ι))
    (N := G.restrict (f ⁻¹ᵁ W).ι) (U := ⊤) (V := ⊤)
    (s := originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
      (M := M.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ))
    (originalFramedPullbackSection_isFrame
      (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme) (M := M.restrict W.ι)
      (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ))
    (pointIdealLocalTransport f M G e W)

/-- General coefficient version of the checked transported-frame square. -/
private theorem directFixedTransportedFrame_inclusion {T Z : Scheme.{0}} (f : T ⟶ Z)
    (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (i : M ⟶ SheafOfModules.unit Z.ringCatSheaf)
    (k : G ⟶ SheafOfModules.unit T.ringCatSheaf)
    (he : e.hom ≫ k = (Scheme.Modules.pullback f).map i ≫ (pullbackUnitIso f).hom) :
    k.app ((f ⁻¹ᵁ W).ι ''ᵁ ⊤) (directFixedTransportedFrame f M G e W τ hτ) =
      f.appLE W ((f ⁻¹ᵁ W).ι ''ᵁ ⊤) ((f ⁻¹ᵁ W).ι_image_le ⊤) (i.app W τ) := by
  have hTop : ((f ⁻¹ᵁ W).ι ≫ f) ⁻¹ᵁ W = ⊤ := by
    change (f ⁻¹ᵁ W).ι ⁻¹ᵁ (f ⁻¹ᵁ W) = ⊤
    exact (f ⁻¹ᵁ W).ι_preimage_self
  have hsquare := congrArg
    (fun q : (Scheme.Modules.pullback (f ∣_ W)).obj (M.restrict W.ι) ⟶
        SheafOfModules.unit (f ⁻¹ᵁ W).toScheme.ringCatSheaf =>
      q.app ⊤
        (originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
          (M := M.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ)))
    (pointIdealLocalTransport_inclusion f M G e i k he W)
  have hc := pointIdealPulledFrame_coefficient f M W τ hτ i hTop
  have h := hsquare.trans hc
  change ((f ⁻¹ᵁ W).ι.appIso ⊤).hom
    (k.app ((f ⁻¹ᵁ W).ι ''ᵁ ⊤) (directFixedTransportedFrame f M G e W τ hτ)) =
      ((f ⁻¹ᵁ W).ι ≫ f).appLE W ⊤ hTop.ge (i.app W τ) at h
  have hcomp : f.appLE W ((f ⁻¹ᵁ W).ι ''ᵁ ⊤) ((f ⁻¹ᵁ W).ι_image_le ⊤) ≫
      ((f ⁻¹ᵁ W).ι.appIso ⊤).hom =
        ((f ⁻¹ᵁ W).ι ≫ f).appLE W ⊤ hTop.ge := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  apply (ConcreteCategory.bijective_of_isIso ((f ⁻¹ᵁ W).ι.appIso ⊤).hom).1
  exact h.trans (ConcreteCategory.congr_hom hcomp (i.app W τ)).symm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => complexFibre C σ
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "T" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "π₁" => oneGraphFirst (complexFibreMap C σ)
local notation "F" => Functor.obj (Scheme.Modules.pullback π₁) p.val.ker.toModules

/-- The accepted original fixed-point frame is used at the zero parameter. -/
def directFixedBaseOpen (W : (T).Opens) : (X).Opens :=
  pointIdealCommonFrameOpen C σ hSmooth p 0 W

/-- The actual first-projection preimage of the zero-frame domain. -/
def directFixedPreimageOpen (W : (T).Opens) : (Y).Opens :=
  π₁ ⁻¹ᵁ directFixedBaseOpen C σ hSmooth p W

/-- The exact ambient open on which the transported section is defined. -/
def directFixedFrameOpen (W : (T).Opens) : (Y).Opens :=
  (directFixedPreimageOpen C σ hSmooth p W).ι ''ᵁ ⊤

theorem directFixedFrameOpen_le (W : (T).Opens) :
    directFixedFrameOpen C σ hSmooth p W ≤ π₁ ⁻¹ᵁ directFixedBaseOpen C σ hSmooth p W :=
  (directFixedPreimageOpen C σ hSmooth p W).ι_image_le ⊤

/-- A section of the genuine first-projection pullback of the original p-ideal. -/
def directFixedFrame (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(F, directFixedFrameOpen C σ hSmooth p W) :=
  directFixedTransportedFrame π₁ p.val.ker.toModules F (Iso.refl _)
    (directFixedBaseOpen C σ hSmooth p W)
    (originalFixedCommonFrame C σ hSmooth p 0 h0 W τ hτ)
    (originalFixedCommonFrame_isFrame C σ hSmooth p 0 h0 W τ hτ)

theorem directFixedFrame_isFrame (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn («X» := Y) (M := F)
      (U := directFixedFrameOpen C σ hSmooth p W)
      (directFixedFrame C σ hSmooth p h0 W τ hτ)
      (directFixedFrameOpen C σ hSmooth p W) :=
  originalGlobalFrame_isFrameOn_image (directFixedPreimageOpen C σ hSmooth p W).ι
    F ⊤ _
    (directFixedTransportedFrame_isFrame π₁ p.val.ker.toModules F (Iso.refl _)
      (directFixedBaseOpen C σ hSmooth p W)
      (originalFixedCommonFrame C σ hSmooth p 0 h0 W τ hτ)
      (originalFixedCommonFrame_isFrame C σ hSmooth p 0 h0 W τ hτ))

/-- The literal original pulled inclusion, in the exact ambient section ring. -/
theorem directFixedFrame_inclusion (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    (originalPulledInclusion («X» := X) («Y» := Y) (M := p.val.ker.toModules)
      π₁ p.val.ker.toModulesι).app (directFixedFrameOpen C σ hSmooth p W)
        (directFixedFrame C σ hSmooth p h0 W τ hτ) =
      (π₁).appLE (directFixedBaseOpen C σ hSmooth p W)
        (directFixedFrameOpen C σ hSmooth p W) (directFixedFrameOpen_le C σ hSmooth p W)
        (p.val.ker.toModulesι.app (directFixedBaseOpen C σ hSmooth p W)
          (originalFixedCommonFrame C σ hSmooth p 0 h0 W τ hτ)) :=
  directFixedTransportedFrame_inclusion π₁ p.val.ker.toModules F (Iso.refl _)
    (directFixedBaseOpen C σ hSmooth p W)
    (originalFixedCommonFrame C σ hSmooth p 0 h0 W τ hτ)
    (originalFixedCommonFrame_isFrame C σ hSmooth p 0 h0 W τ hτ)
    p.val.ker.toModulesι (originalPulledInclusion π₁ p.val.ker.toModulesι)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)

/-- The base coefficient has the accepted zero-frame origin, before pullback. -/
theorem directFixedBaseFrame_inclusion_zero (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    p.val.ker.toModulesι.app (directFixedBaseOpen C σ hSmooth p W)
        (originalFixedCommonFrame C σ hSmooth p 0 h0 W τ hτ) =
      (X).presheaf.map (homOfLE (show directFixedBaseOpen C σ hSmooth p W ≤
        pointIdealGlobalFrameOpen C σ hSmooth p 0 W from inf_le_right)).op
        ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app
          (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
          (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)) := by
  have hn := ConcreteCategory.congr_hom
    ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.mapPresheaf.naturality
      (homOfLE (show directFixedBaseOpen C σ hSmooth p W ≤
        pointIdealGlobalFrameOpen C σ hSmooth p 0 W from inf_le_right)).op)
    (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ)
  exact (originalFixedCommonFrame_inclusion C σ hSmooth p 0 h0 W τ hτ).trans hn

/-- The pulled coefficient keeps the same zero-parameter scalar origin. -/
theorem directFixedFrame_inclusion_zero (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W) :
    (originalPulledInclusion («X» := X) («Y» := Y) (M := p.val.ker.toModules)
      π₁ p.val.ker.toModulesι).app (directFixedFrameOpen C σ hSmooth p W)
        (directFixedFrame C σ hSmooth p h0 W τ hτ) =
      (π₁).appLE (directFixedBaseOpen C σ hSmooth p W)
        (directFixedFrameOpen C σ hSmooth p W) (directFixedFrameOpen_le C σ hSmooth p W)
        ((X).presheaf.map (homOfLE (show directFixedBaseOpen C σ hSmooth p W ≤
            pointIdealGlobalFrameOpen C σ hSmooth p 0 W from inf_le_right)).op
          ((originalChartPoint C σ hSmooth p 0).val.ker.toModulesι.app
            (pointIdealGlobalFrameOpen C σ hSmooth p 0 W)
            (originalPointGlobalFrame C σ hSmooth p 0 h0 W τ hτ))) :=
  (directFixedFrame_inclusion C σ hSmooth p h0 W τ hτ).trans
    (congrArg
      (fun c : Γ(X, directFixedBaseOpen C σ hSmooth p W) =>
        (π₁).appLE (directFixedBaseOpen C σ hSmooth p W)
          (directFixedFrameOpen C σ hSmooth p W)
          (directFixedFrameOpen_le C σ hSmooth p W) c)
      (directFixedBaseFrame_inclusion_zero C σ hSmooth p h0 W τ hτ))

/-- Membership uses only the actual first projection of the genuine pair point. -/
theorem directFixedFrameOpen_mem (W : (T).Opens) (x q : ComplexRationalPoint C σ)
    (hx : x.val default ∈ directFixedBaseOpen C σ hSmooth p W) :
    originalDivisorPairPoint C σ x q default ∈ directFixedFrameOpen C σ hSmooth p W := by
  simp only [directFixedFrameOpen, Scheme.Opens.ι_image_top, directFixedPreimageOpen,
    Scheme.Hom.mem_preimage]
  change (originalDivisorPairPoint C σ x q ≫ π₁) default ∈ _
  rw [originalDivisorPairPoint_first]
  exact hx

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
