import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalFactors
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalDiagonalFrame
import RequestProject.Archimedean.ThetaFamily.OriginalPointIdealFrameTransport

/-!
# The canonical outer frame of the original global divisor family

The open is the actual diagonal-support complement intersected with the
first-projection preimage of the original fixed-point support complement.
The moving factor is the literal original diagonal inclusion viewed in its
dual. The fixed factor is the genuine pullback of the canonical complement
frame, transported by the existing pullback/restriction comparison. Its
original pulled inclusion has coefficient one, also on every smaller open.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

section PulledComplement

/-- Consume the accepted transport while its module and open parameters are opaque. -/
private def originalOuterTransportedFrame {T Z : Scheme.{0}} (f : T ⟶ Z)
    (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(G.restrict (f ⁻¹ᵁ W).ι, ⊤) :=
  (ChosenChartProduct.pointIdealLocalTransport f M G e W).hom.app ⊤
    (originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
      (M := M.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ))

private theorem originalOuterTransportedFrame_isFrame {T Z : Scheme.{0}} (f : T ⟶ Z)
    (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (X := (f ⁻¹ᵁ W).toScheme)
      (M := G.restrict (f ⁻¹ᵁ W).ι) (U := ⊤)
      (originalOuterTransportedFrame f M G e W τ hτ) ⊤ :=
  Scheme.Modules.IsFrameOn.map_iso (X := (f ⁻¹ᵁ W).toScheme)
    (M := (Scheme.Modules.pullback (f ∣_ W)).obj (M.restrict W.ι))
    (N := G.restrict (f ⁻¹ᵁ W).ι) (U := ⊤) (V := ⊤)
    (s := originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
      (M := M.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ))
    (originalFramedPullbackSection_isFrame
      (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme) (M := M.restrict W.ι)
      (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ))
    (ChosenChartProduct.pointIdealLocalTransport f M G e W)

/-- The accepted inclusion square preserves the normalized coefficient. -/
private theorem originalOuterTransportedFrame_inclusion {T Z : Scheme.{0}} (f : T ⟶ Z)
    (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (i : M ⟶ SheafOfModules.unit Z.ringCatSheaf)
    (k : G ⟶ SheafOfModules.unit T.ringCatSheaf)
    (he : e.hom ≫ k = (Scheme.Modules.pullback f).map i ≫ (pullbackUnitIso f).hom)
    (hτOne : i.app W τ = (1 : Γ(Z, W))) :
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι).map k ≫
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ W).ι).hom).app ⊤
        (originalOuterTransportedFrame f M G e W τ hτ) =
      (1 : Γ((f ⁻¹ᵁ W).toScheme, ⊤)) := by
  have hTop : ((f ⁻¹ᵁ W).ι ≫ f) ⁻¹ᵁ W = ⊤ := by
    change (f ⁻¹ᵁ W).ι ⁻¹ᵁ (f ⁻¹ᵁ W) = ⊤
    exact (f ⁻¹ᵁ W).ι_preimage_self
  have hsquare := congrArg
    (fun q : (Scheme.Modules.pullback (f ∣_ W)).obj (M.restrict W.ι) ⟶
        SheafOfModules.unit (f ⁻¹ᵁ W).toScheme.ringCatSheaf =>
      q.app ⊤
        (originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
          (M := M.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso M W τ hτ)))
    (ChosenChartProduct.pointIdealLocalTransport_inclusion f M G e i k he W)
  have hc := ChosenChartProduct.pointIdealPulledFrame_coefficient f M W τ hτ i hTop
  rw [hτOne, map_one] at hc
  exact hsquare.trans hc

/-- The normalization also holds in the original ambient section ring. -/
private theorem originalOuterTransportedFrame_globalInclusion {T Z : Scheme.{0}}
    (f : T ⟶ Z) (M : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj M ≅ G) (W : Z.Opens)
    (τ : Γ(M, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (i : M ⟶ SheafOfModules.unit Z.ringCatSheaf)
    (k : G ⟶ SheafOfModules.unit T.ringCatSheaf)
    (he : e.hom ≫ k = (Scheme.Modules.pullback f).map i ≫ (pullbackUnitIso f).hom)
    (hτOne : i.app W τ = (1 : Γ(Z, W))) :
    k.app ((f ⁻¹ᵁ W).ι ''ᵁ ⊤) (originalOuterTransportedFrame f M G e W τ hτ) =
      (1 : Γ(T, (f ⁻¹ᵁ W).ι ''ᵁ ⊤)) := by
  have h := originalOuterTransportedFrame_inclusion f M G e W τ hτ i k he hτOne
  change ((f ⁻¹ᵁ W).ι.appIso ⊤).hom
    (k.app ((f ⁻¹ᵁ W).ι ''ᵁ ⊤) (originalOuterTransportedFrame f M G e W τ hτ)) =
      (1 : Γ((f ⁻¹ᵁ W).toScheme, ⊤)) at h
  apply (ConcreteCategory.bijective_of_isIso ((f ⁻¹ᵁ W).ι.appIso ⊤).hom).1
  exact h.trans (((f ⁻¹ᵁ W).ι.appIso ⊤).hom.hom.map_one).symm

variable {T Z : Scheme.{0}} (f : T ⟶ Z) (I : Z.IdealSheafData)

local notation "U₀" => complementOpen I.subschemeι
local notation "F" => Functor.obj (Scheme.Modules.pullback f) I.toModules

/-- The actual specialization uses the literal pullback and its identity comparison. -/
private def originalOuterComplementLocal :=
  originalOuterTransportedFrame f I.toModules F (Iso.refl _) U₀
    (originalIdealComplementSection I U₀ le_rfl)
    (originalIdealComplementSection_isFrame I U₀ le_rfl)

private theorem originalOuterComplementLocal_isFrame :
    Scheme.Modules.IsFrameOn (X := (f ⁻¹ᵁ U₀).toScheme)
      (M := (F).restrict (f ⁻¹ᵁ U₀).ι) (U := ⊤)
      (originalOuterComplementLocal f I) ⊤ :=
  originalOuterTransportedFrame_isFrame f I.toModules F (Iso.refl _) U₀
    (originalIdealComplementSection I U₀ le_rfl)
    (originalIdealComplementSection_isFrame I U₀ le_rfl)

/-- No comparison or frame premise remains in the actual pulled-ideal coefficient. -/
private theorem originalOuterComplementLocal_globalInclusion :
    (originalPulledInclusion (X := Z) (Y := T) (M := I.toModules)
      f I.toModulesι).app ((f ⁻¹ᵁ U₀).ι ''ᵁ ⊤)
      (originalOuterComplementLocal f I) =
      (1 : Γ(T, (f ⁻¹ᵁ U₀).ι ''ᵁ ⊤)) :=
  originalOuterTransportedFrame_globalInclusion f I.toModules F (Iso.refl _) U₀
    (originalIdealComplementSection I U₀ le_rfl)
    (originalIdealComplementSection_isFrame I U₀ le_rfl)
    I.toModulesι (originalPulledInclusion f I.toModulesι)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)
    (originalIdealComplementSection_inclusion I U₀ le_rfl)

end PulledComplement

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p : ComplexRationalPoint C σ)

local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "π₁" => oneGraphFirst (complexFibreMap C σ)
local notation "J" => Scheme.Hom.ker (oneGraphSection (complexFibreMap C σ))
local notation "P" => p.val.ker
local notation "F" => Functor.obj (Scheme.Modules.pullback π₁)
  (Scheme.IdealSheafData.toModules P)
local notation "U₀" => complementOpen (Scheme.IdealSheafData.subschemeι P)
local notation "B" => @Functor.obj (Scheme.Opens (complexFibre C σ)) _ (Scheme.Opens Y) _
  (TopologicalSpace.Opens.map (CategoryTheory.Functor.map Scheme.forgetToTop π₁)) U₀

/-- The genuine open outside the moving diagonal and the original fixed support. -/
def originalGlobalDivisorOuterOpen : (Y).Opens :=
  complementOpen (J).subschemeι ⊓ B

private theorem originalGlobalDivisorOuter_le_fixedImage :
    originalGlobalDivisorOuterOpen C σ p ≤ (B).ι ''ᵁ ⊤ := by
  rw [Scheme.Opens.ι_image_top]
  exact inf_le_right

/-- The canonical fixed factor is the actual pulled complement frame, restricted
only along the literal inclusion of the common outer open. -/
def originalGlobalDivisorOuterFixed :
    Γ(F, originalGlobalDivisorOuterOpen C σ p) :=
  (F).presheaf.map (homOfLE (originalGlobalDivisorOuter_le_fixedImage C σ p)).op
    (originalOuterComplementLocal π₁ P)

/-- The original first-projection pulled inclusion has coefficient one. -/
theorem originalGlobalDivisorOuterFixed_inclusion :
    (originalPulledInclusion π₁ (P).toModulesι).app
      (originalGlobalDivisorOuterOpen C σ p) (originalGlobalDivisorOuterFixed C σ p) =
      (1 : Γ(Y, originalGlobalDivisorOuterOpen C σ p)) := by
  have hn := ConcreteCategory.congr_hom
    ((originalPulledInclusion π₁ (P).toModulesι).mapPresheaf.naturality
      (homOfLE (originalGlobalDivisorOuter_le_fixedImage C σ p)).op)
    (originalOuterComplementLocal π₁ P)
  change (originalPulledInclusion π₁ (P).toModulesι).app
      (originalGlobalDivisorOuterOpen C σ p) (originalGlobalDivisorOuterFixed C σ p) =
    (Y).presheaf.map (homOfLE (originalGlobalDivisorOuter_le_fixedImage C σ p)).op
      ((originalPulledInclusion π₁ (P).toModulesι).app ((B).ι ''ᵁ ⊤)
        (originalOuterComplementLocal π₁ P)) at hn
  have hcoefficient :
      (originalPulledInclusion π₁ (P).toModulesι).app ((B).ι ''ᵁ ⊤)
        (originalOuterComplementLocal π₁ P) =
        (1 : Γ(Y, (B).ι ''ᵁ ⊤)) :=
    originalOuterComplementLocal_globalInclusion π₁ P
  rw [hn, hcoefficient, map_one]

/-- The fixed section is a genuine frame, transported through actual module
isomorphisms and restricted to the specified outer open. -/
theorem originalGlobalDivisorOuterFixed_isFrame :
    Scheme.Modules.IsFrameOn (originalGlobalDivisorOuterFixed C σ p)
      (originalGlobalDivisorOuterOpen C σ p) := by
  have h := ChosenChartProduct.originalGlobalFrame_isFrameOn_image
    (B).ι F ⊤ (originalOuterComplementLocal π₁ P)
    (originalOuterComplementLocal_isFrame π₁ P)
  exact (h.map (homOfLE (originalGlobalDivisorOuter_le_fixedImage C σ p))).mono
    (originalGlobalDivisorOuter_le_fixedImage C σ p)

/-- Every smaller actual open retains the original fixed coefficient one. -/
theorem originalGlobalDivisorOuterFixed_restrict_inclusion (V : (Y).Opens)
    (hV : V ≤ originalGlobalDivisorOuterOpen C σ p) :
    (originalPulledInclusion π₁ (P).toModulesι).app V
      ((F).presheaf.map (homOfLE hV).op (originalGlobalDivisorOuterFixed C σ p)) =
      (1 : Γ(Y, V)) := by
  have hn := ConcreteCategory.congr_hom
    ((originalPulledInclusion π₁ (P).toModulesι).mapPresheaf.naturality (homOfLE hV).op)
    (originalGlobalDivisorOuterFixed C σ p)
  change (originalPulledInclusion π₁ (P).toModulesι).app V
      ((F).presheaf.map (homOfLE hV).op (originalGlobalDivisorOuterFixed C σ p)) =
    (Y).presheaf.map (homOfLE hV).op
      ((originalPulledInclusion π₁ (P).toModulesι).app
        (originalGlobalDivisorOuterOpen C σ p) (originalGlobalDivisorOuterFixed C σ p)) at hn
  rw [hn, originalGlobalDivisorOuterFixed_inclusion, map_one]

/-- The moving dual is the literal original diagonal inclusion as a local-Hom section. -/
def originalGlobalDivisorOuterMovingDual :
    Γ(Scheme.Modules.dual (J).toModules, originalGlobalDivisorOuterOpen C σ p) :=
  originalModuleHomSection (J).toModulesι (originalGlobalDivisorOuterOpen C σ p)

theorem originalGlobalDivisorOuterMovingDual_isFrame :
    Scheme.Modules.IsFrameOn (originalGlobalDivisorOuterMovingDual C σ p)
      (originalGlobalDivisorOuterOpen C σ p) := by
  change Scheme.Modules.IsFrameOn
    (originalModuleHomSection (J).toModulesι (originalGlobalDivisorOuterOpen C σ p)) _
  rw [originalIdealComplementDualSection J (originalGlobalDivisorOuterOpen C σ p) inf_le_left]
  exact Scheme.Modules.isFrameOn_dualFrame _
    (originalIdealComplementSection_isFrame J (originalGlobalDivisorOuterOpen C σ p) inf_le_left)

/-- The moving inclusion-dual pairs to one with the canonical moving ideal frame. -/
theorem originalGlobalDivisorOuterMovingDual_eval :
    Scheme.Modules.localHomEval (originalGlobalDivisorOuterMovingDual C σ p)
      (originalIdealComplementSection J (originalGlobalDivisorOuterOpen C σ p) inf_le_left) =
      (1 : Γ(Y, originalGlobalDivisorOuterOpen C σ p)) :=
  originalIdealComplementSection_inclusion J (originalGlobalDivisorOuterOpen C σ p) inf_le_left

/-- The actual global outer section of dual(I_delta) tensor first^*(I_p). -/
def originalGlobalDivisorOuterSection :
    Γ(originalDivisorGlobalFamily C σ p, originalGlobalDivisorOuterOpen C σ p) :=
  sheafTensorSection (Scheme.Modules.dual (J).toModules) F
    (originalGlobalDivisorOuterOpen C σ p)
    (originalGlobalDivisorOuterMovingDual C σ p ⊗ₜ[Γ(Y, originalGlobalDivisorOuterOpen C σ p)]
      originalGlobalDivisorOuterFixed C σ p)

/-- The specified outer section is a genuine frame of the actual global family. -/
theorem originalGlobalDivisorOuterSection_isFrame
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Scheme.Modules.IsFrameOn (originalGlobalDivisorOuterSection C σ p)
      (originalGlobalDivisorOuterOpen C σ p) :=
  originalTensorFrame_isFrameOn
    (originalGlobalMovingDual_locallyRankOne C σ hSmooth)
    (originalGlobalFixedFactor_locallyRankOne C σ hSmooth p)
    _ _ (originalGlobalDivisorOuterMovingDual_isFrame C σ p)
    (originalGlobalDivisorOuterFixed_isFrame C σ p)

/-- Restriction retains the original moving inclusion-dual and the same fixed
section; its fixed coefficient remains one by the preceding theorem. -/
theorem originalGlobalDivisorOuterSection_restrict (V : (Y).Opens)
    (hV : V ≤ originalGlobalDivisorOuterOpen C σ p) :
    (originalDivisorGlobalFamily C σ p).presheaf.map (homOfLE hV).op
      (originalGlobalDivisorOuterSection C σ p) =
    sheafTensorSection (Scheme.Modules.dual (J).toModules) F V
      (originalModuleHomSection (J).toModulesι V ⊗ₜ[Γ(Y, V)]
        (F).presheaf.map (homOfLE hV).op (originalGlobalDivisorOuterFixed C σ p)) := by
  change (sheafTensor (Scheme.Modules.dual (J).toModules) F).presheaf.map
      (homOfLE hV).op
      (sheafTensorSection _ _ (originalGlobalDivisorOuterOpen C σ p)
        (originalGlobalDivisorOuterMovingDual C σ p ⊗ₜ[Γ(Y, originalGlobalDivisorOuterOpen C σ p)]
          originalGlobalDivisorOuterFixed C σ p)) = _
  rw [originalTensorSection_restrict]
  change sheafTensorSection _ _ V
    (((Scheme.Modules.localHom (J).toModules (SheafOfModules.unit (Y).ringCatSheaf)).presheaf.map
      (homOfLE hV).op (originalModuleHomSection (J).toModulesι
        (originalGlobalDivisorOuterOpen C σ p))) ⊗ₜ[Γ(Y, V)] _) = _
  rw [originalModuleHomSection_restrict]
  rfl

end ArithCoh.Archimedean.ThetaFamily
