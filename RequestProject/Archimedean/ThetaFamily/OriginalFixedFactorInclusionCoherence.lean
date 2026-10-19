import RequestProject.Archimedean.ThetaFamily.OriginalFramedInclusion
import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-!
# Inclusion coherence consumed by the actual fixed-factor comparison

This extracted opaque-scheme/module prefix exports only the six inclusion
triangles consumed by OriginalDivisorFixedFactor. The earlier unit helpers
and the restricted-inclusion carrier remain private.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

section IncludedPullbackCoherence

variable {X Y Z : Scheme.{0}}

private theorem originalPullbackUnit_mate (f : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    (pullbackUnitIso f).hom = _
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom

private theorem originalRestrictPullbackUnit_hom (j : X ⟶ Y) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctorIsoPullback j).hom.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (pullbackUnitIso j).hom = (Scheme.Modules.restrictUnitIso j).hom := by
  apply ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).injective
  change (Scheme.Modules.restrictAdjunction j).unit.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app
          (SheafOfModules.unit Y.ringCatSheaf) ≫ (pullbackUnitIso j).hom) =
    (Scheme.Modules.restrictAdjunction j).unit.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.pushforward j).map (Scheme.Modules.restrictUnitIso j).hom
  rw [Functor.map_comp, ← Category.assoc,
    ArithCoh.Archimedean.originalRestrictPullback_unit, originalPullbackUnit_mate]
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  change j.app V s =
    (j.appIso (j ⁻¹ᵁ V)).hom
      (Y.presheaf.map (homOfLE (j.image_preimage_le V)).op s)
  have h : Y.presheaf.map (homOfLE (j.image_preimage_le V)).op ≫
      (j.appIso (j ⁻¹ᵁ V)).hom = j.app V := by
    have h₀ := congrArg
      (fun k : Γ(Y, V) ⟶ Γ(Y, j ''ᵁ j ⁻¹ᵁ V) =>
        k ≫ (j.appIso (j ⁻¹ᵁ V)).hom) (j.app_appIso_inv V)
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h₀.symm
  exact congrArg (fun q => q.hom s) h.symm

private theorem originalUnitToPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward g).map
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app
        (SheafOfModules.unit X.ringCatSheaf) =
      SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  change f.app (g ⁻¹ᵁ V) (g.app V s) = (f ≫ g).app V s
  rfl

private theorem originalPullbackUnit_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app
        (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
      (pullbackUnitIso f).hom = (pullbackUnitIso (f ≫ g)).hom := by
  let b := (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
    (pullbackUnitIso f).hom
  have hf :
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback g).obj (SheafOfModules.unit Z.ringCatSheaf)) ≫
        (Scheme.Modules.pushforward f).map b =
      (pullbackUnitIso g).hom ≫
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
        (pullbackUnitIso f).hom) = _
    rw [Adjunction.homEquiv_naturality_left]
    congr 1
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  change (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app
      (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app
          (SheafOfModules.unit Z.ringCatSheaf) ≫ b) =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app
      (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pushforward (f ≫ g)).map (pullbackUnitIso (f ≫ g)).hom
  rw [originalPullbackUnit_mate]
  rw [Functor.map_comp, ← Category.assoc,
    ArithCoh.Archimedean.originalPullbackComp_unit]
  rw [Category.assoc, Category.assoc,
    ← (Scheme.Modules.pushforwardComp f g).hom.naturality b]
  change _ ≫ (_ ≫ (Scheme.Modules.pushforward g).map
    ((Scheme.Modules.pushforward f).map b) ≫ _) = _
  rw [← Category.assoc
    ((Scheme.Modules.pushforward g).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj (SheafOfModules.unit Z.ringCatSheaf))))
    ((Scheme.Modules.pushforward g).map ((Scheme.Modules.pushforward f).map b))
    ((Scheme.Modules.pushforwardComp f g).hom.app _),
    ← Functor.map_comp, hf]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      (SheafOfModules.unit Z.ringCatSheaf))
    ((Scheme.Modules.pushforward g).map (pullbackUnitIso g).hom),
    originalPullbackUnit_mate]
  exact originalUnitToPushforward_comp f g

private theorem originalPullbackUnit_comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).hom.app
        (SheafOfModules.unit Z.ringCatSheaf) ≫
      (pullbackUnitIso (f ≫ g)).hom =
      (Scheme.Modules.pullback f).map (pullbackUnitIso g).hom ≫
        (pullbackUnitIso f).hom := by
  apply (cancel_epi ((Scheme.Modules.pullbackComp f g).inv.app
    (SheafOfModules.unit Z.ringCatSheaf))).1
  simpa only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] using
    (originalPullbackUnit_comp_inv f g).symm

private theorem originalPullbackUnit_congr {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h).hom.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (pullbackUnitIso g).hom = (pullbackUnitIso f).hom := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]

/-- The actual restriction of an inclusion, including its unit identification. -/
private def fixedFactorRestrictedInclusion (j : X ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} (i : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    M.restrict j ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor j).map i ≫ (Scheme.Modules.restrictUnitIso j).hom

theorem fixedFactorRestriction_inclusion (j : X ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} (i : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫
      originalPulledInclusion j i = fixedFactorRestrictedInclusion j i := by
  dsimp only [originalPulledInclusion, fixedFactorRestrictedInclusion]
  rw [← Category.assoc, ← (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality i,
    Category.assoc, originalRestrictPullbackUnit_hom]

theorem fixedFactorPullbackComp_inclusion (a : X ⟶ Y) (b : Y ⟶ Z)
    {M : Z.Modules} (i : M ⟶ SheafOfModules.unit Z.ringCatSheaf) :
    (Scheme.Modules.pullbackComp a b).hom.app M ≫
      originalPulledInclusion (a ≫ b) i =
    originalPulledInclusion a (originalPulledInclusion b i) := by
  simp only [originalPulledInclusion, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, ← (Scheme.Modules.pullbackComp a b).hom.naturality i,
    Category.assoc, originalPullbackUnit_comp_hom]
  simp only [Functor.comp_map]

theorem fixedFactorPullbackComp_inv_inclusion (a : X ⟶ Y) (b : Y ⟶ Z)
    {M : Z.Modules} (i : M ⟶ SheafOfModules.unit Z.ringCatSheaf) :
    (Scheme.Modules.pullbackComp a b).inv.app M ≫
      originalPulledInclusion a (originalPulledInclusion b i) =
    originalPulledInclusion (a ≫ b) i := by
  rw [← fixedFactorPullbackComp_inclusion a b i]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

theorem fixedFactorPullbackCongr_inclusion {a b : X ⟶ Y} (h : a = b)
    {M : Y.Modules} (i : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullbackCongr h).hom.app M ≫ originalPulledInclusion b i =
      originalPulledInclusion a i := by
  dsimp only [originalPulledInclusion]
  rw [← Category.assoc, ← (Scheme.Modules.pullbackCongr h).hom.naturality i,
    Category.assoc, originalPullbackUnit_congr]

theorem fixedFactorPullbackMap_inclusion (a : X ⟶ Y)
    {M N : Y.Modules} (u : M ⟶ N)
    (i : M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (k : N ⟶ SheafOfModules.unit Y.ringCatSheaf) (hu : u ≫ k = i) :
    (Scheme.Modules.pullback a).map u ≫ originalPulledInclusion a k =
      originalPulledInclusion a i := by
  dsimp only [originalPulledInclusion]
  rw [← Category.assoc, ← Functor.map_comp, hu]

/-- Normalize restriction through an isomorphism before specializing the scheme maps. -/
theorem fixedFactorRestrictIso_inclusion (j : X ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} {P : X.Modules}
    (e : P ≅ M.restrict j) (u : M ≅ N)
    (i : M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (k : N ⟶ SheafOfModules.unit Y.ringCatSheaf) (hu : u.hom ≫ k = i) :
    (e ≪≫ (Scheme.Modules.restrictFunctor j).mapIso u).hom ≫
      fixedFactorRestrictedInclusion j k =
    e.hom ≫ fixedFactorRestrictedInclusion j i := by
  simp only [fixedFactorRestrictedInclusion, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← Functor.map_comp_assoc, hu]

end IncludedPullbackCoherence

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
