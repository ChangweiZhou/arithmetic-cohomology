import RequestProject.Archimedean.ThetaFamily.OriginalFramedInclusion
import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-!
# Inclusion-normalized local transport consumed by the original point-ideal frame

These opaque-parameter proofs are the exact coherent transport and coefficient
proofs extracted from the actual slice-frame receiver. Only its three consumed
transport, inclusion, and coefficient endpoints are exposed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {X Y Z : Scheme.{0}}

/-- The existing pullback-unit isomorphism is the adjoint of the structure map. -/
private theorem originalPullbackUnit_mate (f : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    (pullbackUnitIso f).hom = _
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom

/-- The canonical left-adjoint uniqueness comparison preserves the unit. -/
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

/-- The inverse comparison also preserves the normalized unit. -/
private theorem originalRestrictPullbackUnit_inv (j : X ⟶ Y) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctorIsoPullback j).inv.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.restrictUnitIso j).hom = (pullbackUnitIso j).hom := by
  rw [← originalRestrictPullbackUnit_hom j]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Structure maps compose literally after the canonical pushforward comparison. -/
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

/-- Composition of actual pullbacks preserves their normalized units. -/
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

/-- Forward form of the composition coherence. -/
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

/-- Equality transport preserves the normalized unit, independently of its proof. -/
private theorem originalPullbackUnit_congr {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h).hom.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (pullbackUnitIso g).hom = (pullbackUnitIso f).hom := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]

/-- The requested generic normalized unit square for the existing comparison. -/
private theorem originalPullbackRestrictionUnit_square (f : X ⟶ Y) (U : Y.Opens) :
    (pullbackRestrictionIso f (SheafOfModules.unit Y.ringCatSheaf) U).hom ≫
      (Scheme.Modules.pullback (f ∣_ U)).map
        (Scheme.Modules.restrictUnitIso U.ι).hom ≫
      (pullbackUnitIso (f ∣_ U)).hom =
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map (pullbackUnitIso f).hom ≫
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom := by
  have hinner :
      (Scheme.Modules.pullback (f ∣_ U)).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app
            (SheafOfModules.unit Y.ringCatSheaf)) ≫
        (Scheme.Modules.pullback (f ∣_ U)).map
          (Scheme.Modules.restrictUnitIso U.ι).hom ≫
        (pullbackUnitIso (f ∣_ U)).hom =
      (Scheme.Modules.pullback (f ∣_ U)).map (pullbackUnitIso U.ι).hom ≫
        (pullbackUnitIso (f ∣_ U)).hom := by
    rw [← Category.assoc, ← Functor.map_comp, originalRestrictPullbackUnit_inv]
  simp only [pullbackRestrictionIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [hinner, originalPullbackUnit_comp_inv,
    originalPullbackUnit_congr, originalPullbackUnit_comp_hom]
  rw [← Category.assoc,
    ← (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).hom.naturality
      (pullbackUnitIso f).hom,
    Category.assoc, originalRestrictPullbackUnit_hom]



/-- Naturality of precisely the existing five-factor comparison. -/
private theorem pointIdealRestriction_naturality {T Z : Scheme.{0}}
    (f : T ⟶ Z) {F G : Z.Modules} (u : F ⟶ G) (W : Z.Opens) :
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι).map
        ((Scheme.Modules.pullback f).map u) ≫ (pullbackRestrictionIso f G W).hom =
      (pullbackRestrictionIso f F W).hom ≫
        (Scheme.Modules.pullback (f ∣_ W)).map
          ((Scheme.Modules.restrictFunctor W.ι).map u) := by
  let e : Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι ≅
      Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.pullback (f ∣_ W) :=
    Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
        (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ W).ι) ≪≫
      Scheme.Modules.pullbackComp (f ⁻¹ᵁ W).ι f ≪≫
      Scheme.Modules.pullbackCongr (morphismRestrict_ι f W).symm ≪≫
      (Scheme.Modules.pullbackComp (f ∣_ W) W.ι).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm
        (Scheme.Modules.pullback (f ∣_ W))
  exact e.hom.naturality u

/-- The five-factor comparison preserves the actual included coefficient. -/
private theorem pointIdealRestriction_inclusion {T Z : Scheme.{0}}
    (f : T ⟶ Z) (F : Z.Modules)
    (i : F ⟶ SheafOfModules.unit Z.ringCatSheaf) (W : Z.Opens) :
    (pullbackRestrictionIso f F W).hom ≫
      (Scheme.Modules.pullback (f ∣_ W)).map
        ((Scheme.Modules.restrictFunctor W.ι).map i ≫
          (Scheme.Modules.restrictUnitIso W.ι).hom) ≫
      (pullbackUnitIso (f ∣_ W)).hom =
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι).map
      ((Scheme.Modules.pullback f).map i ≫ (pullbackUnitIso f).hom) ≫
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ W).ι).hom := by
  rw [Functor.map_comp, Category.assoc]
  have hn := congrArg (fun k => k ≫
      (Scheme.Modules.pullback (f ∣_ W)).map
        (Scheme.Modules.restrictUnitIso W.ι).hom ≫
      (pullbackUnitIso (f ∣_ W)).hom)
    (pointIdealRestriction_naturality f i W).symm
  simp only [Category.assoc] at hn
  rw [hn, originalPullbackRestrictionUnit_square, Functor.map_comp, Category.assoc]

/-- One shared origin for the exact local transport consumed below. -/
def pointIdealLocalTransport {T Z : Scheme.{0}} (f : T ⟶ Z)
    (F : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj F ≅ G) (W : Z.Opens) :
    (Scheme.Modules.pullback (f ∣_ W)).obj (F.restrict W.ι) ≅
      G.restrict (f ⁻¹ᵁ W).ι :=
  (pullbackRestrictionIso f F W).symm ≪≫
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι).mapIso e

theorem pointIdealLocalTransport_inclusion {T Z : Scheme.{0}}
    (f : T ⟶ Z) (F : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj F ≅ G)
    (i : F ⟶ SheafOfModules.unit Z.ringCatSheaf)
    (k : G ⟶ SheafOfModules.unit T.ringCatSheaf)
    (he : e.hom ≫ k = (Scheme.Modules.pullback f).map i ≫ (pullbackUnitIso f).hom)
    (W : Z.Opens) :
    (pointIdealLocalTransport f F G e W).hom ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ W).ι).map k ≫
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ W).ι).hom =
    (Scheme.Modules.pullback (f ∣_ W)).map
      ((Scheme.Modules.restrictFunctor W.ι).map i ≫
        (Scheme.Modules.restrictUnitIso W.ι).hom) ≫
      (pullbackUnitIso (f ∣_ W)).hom := by
  apply (cancel_epi (pullbackRestrictionIso f F W).hom).1
  simp only [pointIdealLocalTransport, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, he]
  exact (pointIdealRestriction_inclusion f F i W).symm

/-- The existing restricted frame has the original included section as coefficient. -/
private theorem pointIdealRestrictedFrame_coefficient {Z : Scheme.{0}}
    (F : Z.Modules) (W : Z.Opens) (τ : Γ(F, W))
    (hτ : Scheme.Modules.IsFrameOn τ W)
    (i : F ⟶ SheafOfModules.unit Z.ringCatSheaf) :
    ((Scheme.Modules.restrictFunctor W.ι).map i ≫
      (Scheme.Modules.restrictUnitIso W.ι).hom).app ⊤
      ((sectionFrameRestrictionUnitIso F W τ hτ).inv.app ⊤ (1 : Γ(W.toScheme, ⊤))) =
    W.ι.appLE W ⊤ W.ι_preimage_self.ge (i.app W τ) := by
  rw [Scheme.Opens.ι_appLE]
  change (W.ι.appIso ⊤).hom
      (i.app (W.ι ''ᵁ ⊤)
        ((sectionFrameRestrictionUnitIso F W τ hτ).inv.val.app (op ⊤)
          (1 : Γ(W.toScheme, ⊤)))) =
    Z.presheaf.map (homOfLE (W.ι_image_le ⊤)).op (i.app W τ)
  rw [sectionFrameRestrictionUnitIso_inv_apply]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_hom, Iso.refl_inv, CommRingCat.id_apply]
  change i.app (W.ι ''ᵁ ⊤)
      ((1 : Γ(Z, W.ι ''ᵁ ⊤)) • F.presheaf.map (homOfLE (W.ι_image_le ⊤)).op τ) = _
  rw [one_smul]
  exact ConcreteCategory.congr_hom
    (i.mapPresheaf.naturality (homOfLE (W.ι_image_le ⊤)).op) τ

/-- Only the included frame coefficient is normalized; no raw total-unit section is built. -/
theorem pointIdealPulledFrame_coefficient {T Z : Scheme.{0}}
    (f : T ⟶ Z) (F : Z.Modules) (W : Z.Opens) (τ : Γ(F, W))
    (hτ : Scheme.Modules.IsFrameOn τ W)
    (i : F ⟶ SheafOfModules.unit Z.ringCatSheaf)
    (hTop : ((f ⁻¹ᵁ W).ι ≫ f) ⁻¹ᵁ W = ⊤) :
    (originalPulledInclusion (f ∣_ W)
      ((Scheme.Modules.restrictFunctor W.ι).map i ≫
        (Scheme.Modules.restrictUnitIso W.ι).hom)).app ⊤
      (originalFramedPullbackSection (f ∣_ W)
        (sectionFrameRestrictionUnitIso F W τ hτ)) =
    ((f ⁻¹ᵁ W).ι ≫ f).appLE W ⊤ hTop.ge (i.app W τ) := by
  rw [originalPulledInclusion_frame, pointIdealRestrictedFrame_coefficient]
  have he : W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ (f ∣_ W).appTop =
      ((f ⁻¹ᵁ W).ι ≫ f).appLE W ⊤ hTop.ge := by
    have ht : (f ∣_ W).appLE (⊤ : W.toScheme.Opens)
        (⊤ : (f ⁻¹ᵁ W).toScheme.Opens) le_rfl = (f ∣_ W).appTop :=
      Scheme.Hom.appLE_eq_app (f ∣_ W) (U := ⊤)
    simpa only [ht, morphismRestrict_ι] using
      (Scheme.Hom.appLE_comp_appLE (f ∣_ W) W.ι W
        (⊤ : W.toScheme.Opens) (⊤ : (f ⁻¹ᵁ W).toScheme.Opens)
        W.ι_preimage_self.ge le_rfl)
  exact congrArg (fun k => k.hom (i.app W τ)) he

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
