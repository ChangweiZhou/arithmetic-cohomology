import RequestProject.Archimedean.AffineTildePullbackUnitNormalization
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Composition coherence for the actual affine tilde/pullback comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
universe u

/-- The actual affine global-section comparison respects composition. -/
theorem affinePushforwardSectionsNatIso_comp
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) (N : (Spec B).Modules) :
    (affinePushforwardSectionsNatIso f).hom.app
        ((Scheme.Modules.pushforward (Spec.map β)).obj N) ≫
      (ModuleCat.restrictScalars f.hom).map
        ((affinePushforwardSectionsNatIso β).hom.app N) =
      (moduleSpecΓFunctor (R := A)).map
        ((Scheme.Modules.pushforwardComp (Spec.map β) (Spec.map f)).hom.app N) ≫
      (moduleSpecΓFunctor (R := A)).map
        ((Scheme.Modules.pushforwardCongr (Spec.map_comp f β).symm).hom.app N) ≫
      (affinePushforwardSectionsNatIso (f ≫ β)).hom.app N ≫
      (ModuleCat.restrictScalarsComp f.hom β.hom).hom.app
        ((moduleSpecΓFunctor (R := B)).obj N) := by
  ext x
  change x = N.presheaf.map (𝟙 _) x
  simp

private theorem conjugate_id_ofNatIsoRight
    {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (e : G ≅ G') :
    conjugateEquiv adj (adj.ofNatIsoRight e) (𝟙 F) = e.hom := by
  ext Y
  simp only [conjugateEquiv_apply_app, NatTrans.id_app, Adjunction.ofNatIsoRight, Adjunction.mkOfHomEquiv_unit_app,
    Equiv.trans_apply, Adjunction.equivHomsetRightOfNatIso_apply,
    Adjunction.homEquiv_unit, Category.assoc]
  rw [G.map_id, G'.map_id]
  simp only [Category.id_comp]
  rw [← e.hom.naturality, ← Category.assoc]
  change (adj.unit.app (G.obj Y) ≫ 𝟙 _) ≫ G.map (adj.counit.app Y) ≫ e.hom.app Y = _
  rw [Category.comp_id, ← Category.assoc, adj.right_triangle_components]
  exact Category.id_comp _

private theorem conjugate_leftAdjointUniq_ofNatIsoRight
    {C D : Type*} [Category C] [Category D]
    {F F' : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (adj' : F' ⊣ G') (e : G ≅ G') :
    conjugateEquiv adj adj' ((adj.ofNatIsoRight e).leftAdjointUniq adj').inv = e.hom := by
  have h : conjugateEquiv (adj.ofNatIsoRight e) adj'
      ((adj.ofNatIsoRight e).leftAdjointUniq adj').inv = 𝟙 G' := by
    simp [Adjunction.leftAdjointUniq, conjugateIsoEquiv]
  simpa only [Category.comp_id, Category.id_comp, h, conjugate_id_ofNatIsoRight] using
    (conjugateEquiv_comp adj (adj.ofNatIsoRight e) adj' (𝟙 F)
      ((adj.ofNatIsoRight e).leftAdjointUniq adj').inv).symm

/-- The inverse affine comparison is the mate of the actual sections map. -/
theorem affineTildePullbackIso_inv_conjugate
    {A B : CommRingCat.{u}} (f : A ⟶ B) :
    conjugateEquiv
      ((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)))
      ((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := B)))
      (affineTildePullbackIso f).inv =
      (affinePushforwardSectionsNatIso f).hom :=
  conjugate_leftAdjointUniq_ofNatIsoRight _ _ _

private theorem adjunction_comp_assoc
    {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃) :
    (a₁.comp a₂).comp a₃ = a₁.comp (a₂.comp a₃) := by
  apply Adjunction.ext
  ext X
  simp only [Adjunction.comp_unit_app, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp, Category.assoc]

/-- The mate of the iterated actual affine comparison. -/
theorem affineTildePullbackIso_iterated_inv_conjugate
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    conjugateEquiv
      (((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
      (((ModuleCat.extendRestrictScalarsAdj f.hom).comp
        (ModuleCat.extendRestrictScalarsAdj β.hom)).comp (tilde.adjunction (R := B)))
      (Functor.whiskerLeft (ModuleCat.extendScalars f.hom)
          (affineTildePullbackIso β).inv ≫
        Functor.whiskerRight (affineTildePullbackIso f).inv
          (Scheme.Modules.pullback (Spec.map β))) =
      Functor.whiskerLeft (Scheme.Modules.pushforward (Spec.map β))
          (affinePushforwardSectionsNatIso f).hom ≫
        Functor.whiskerRight (affinePushforwardSectionsNatIso β).hom
          (ModuleCat.restrictScalars f.hom) := by
  rw [← conjugateEquiv_comp _
    (((ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := T))).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))]
  rw [conjugateEquiv_whiskerRight, affineTildePullbackIso_inv_conjugate]
  rw [adjunction_comp_assoc, adjunction_comp_assoc]
  erw [conjugateEquiv_whiskerLeft
    ((tilde.adjunction (R := T)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
    ((ModuleCat.extendRestrictScalarsAdj β.hom).comp (tilde.adjunction (R := B)))
    (ModuleCat.extendRestrictScalarsAdj f.hom) (affineTildePullbackIso β).inv,
    affineTildePullbackIso_inv_conjugate]

private theorem conjugate_pullbackCongr_inv
    {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction g) (Scheme.Modules.pullbackCongr h).inv =
      (Scheme.Modules.pushforwardCongr h).hom := by
  subst g
  change conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) (𝟙 _) = _
  rw [conjugateEquiv_id]
  ext N U x
  simp

private theorem conjugate_extendScalarsComp_inv
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    conjugateEquiv (ModuleCat.extendRestrictScalarsAdj (β.hom.comp f.hom))
      ((ModuleCat.extendRestrictScalarsAdj f.hom).comp
        (ModuleCat.extendRestrictScalarsAdj β.hom))
      (ModuleCat.extendScalarsComp f.hom β.hom).inv =
      (ModuleCat.restrictScalarsComp f.hom β.hom).hom := by
  simp [ModuleCat.extendScalarsComp, conjugateIsoEquiv]

private theorem affinePullbackComp_inv_conjugate
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    conjugateEquiv
      (((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
      ((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β ≫ Spec.map f)))
      (Functor.whiskerLeft (tilde.functor A)
        (Scheme.Modules.pullbackComp (Spec.map β) (Spec.map f)).inv) =
      Functor.whiskerRight
        (Scheme.Modules.pushforwardComp (Spec.map β) (Spec.map f)).hom
        (moduleSpecΓFunctor (R := A)) := by
  rw [adjunction_comp_assoc]
  exact (conjugateEquiv_whiskerLeft
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β ≫ Spec.map f))
    (tilde.adjunction (R := A))
    (Scheme.Modules.pullbackComp (Spec.map β) (Spec.map f)).inv).trans
      (congrArg (fun τ => Functor.whiskerRight τ (moduleSpecΓFunctor (R := A)))
        (Scheme.Modules.conjugateEquiv_pullbackComp_inv (Spec.map β) (Spec.map f)))

private theorem affinePullbackCongr_inv_conjugate
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    conjugateEquiv
      ((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β ≫ Spec.map f)))
      ((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (f ≫ β))))
      (Functor.whiskerLeft (tilde.functor A)
        (Scheme.Modules.pullbackCongr (Spec.map_comp f β).symm).inv) =
      Functor.whiskerRight
        (Scheme.Modules.pushforwardCongr (Spec.map_comp f β).symm).hom
        (moduleSpecΓFunctor (R := A)) := by
  exact (conjugateEquiv_whiskerLeft
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β ≫ Spec.map f))
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (f ≫ β)))
    (tilde.adjunction (R := A))
    (Scheme.Modules.pullbackCongr (Spec.map_comp f β).symm).inv).trans
      (congrArg (fun τ => Functor.whiskerRight τ (moduleSpecΓFunctor (R := A)))
        (conjugate_pullbackCongr_inv (Spec.map_comp f β).symm))

private theorem affineExtendScalarsComp_inv_conjugate
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    conjugateEquiv
      ((ModuleCat.extendRestrictScalarsAdj (f ≫ β).hom).comp (tilde.adjunction (R := B)))
      (((ModuleCat.extendRestrictScalarsAdj f.hom).comp
        (ModuleCat.extendRestrictScalarsAdj β.hom)).comp (tilde.adjunction (R := B)))
      (Functor.whiskerRight (ModuleCat.extendScalarsComp f.hom β.hom).inv
        (tilde.functor B)) =
      Functor.whiskerLeft (moduleSpecΓFunctor (R := B))
        (ModuleCat.restrictScalarsComp f.hom β.hom).hom := by
  exact (conjugateEquiv_whiskerRight
    (ModuleCat.extendRestrictScalarsAdj (f ≫ β).hom)
    ((ModuleCat.extendRestrictScalarsAdj f.hom).comp
      (ModuleCat.extendRestrictScalarsAdj β.hom))
    (tilde.adjunction (R := B)) (ModuleCat.extendScalarsComp f.hom β.hom).inv).trans
      (congrArg (fun τ => Functor.whiskerLeft (moduleSpecΓFunctor (R := B)) τ)
        (conjugate_extendScalarsComp_inv f β))

private theorem conjugate_comp_four
    {C D : Type*} [Category C] [Category D]
    {L₀ L₁ L₂ L₃ L₄ : C ⥤ D} {R₀ R₁ R₂ R₃ R₄ : D ⥤ C}
    (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (a₃ : L₃ ⊣ R₃) (a₄ : L₄ ⊣ R₄)
    (t₁ : L₁ ⟶ L₀) (t₂ : L₂ ⟶ L₁) (t₃ : L₃ ⟶ L₂) (t₄ : L₄ ⟶ L₃) :
    conjugateEquiv a₀ a₄ (t₄ ≫ t₃ ≫ t₂ ≫ t₁) =
      conjugateEquiv a₀ a₁ t₁ ≫ conjugateEquiv a₁ a₂ t₂ ≫
        conjugateEquiv a₂ a₃ t₃ ≫ conjugateEquiv a₃ a₄ t₄ := by
  rw [← Category.assoc, ← Category.assoc,
    ← conjugateEquiv_comp a₀ a₁ a₄,
    ← conjugateEquiv_comp a₁ a₂ a₄,
    ← conjugateEquiv_comp a₂ a₃ a₄]

/-- The mate of the direct affine comparison with canonical composition maps. -/
theorem affineTildePullbackIso_direct_inv_conjugate
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    conjugateEquiv
      (((tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
      (((ModuleCat.extendRestrictScalarsAdj f.hom).comp
        (ModuleCat.extendRestrictScalarsAdj β.hom)).comp (tilde.adjunction (R := B)))
      (Functor.whiskerRight (ModuleCat.extendScalarsComp f.hom β.hom).inv (tilde.functor B) ≫
        (affineTildePullbackIso (f ≫ β)).inv ≫
        Functor.whiskerLeft (tilde.functor A)
          (Scheme.Modules.pullbackCongr (Spec.map_comp f β).symm).inv ≫
        Functor.whiskerLeft (tilde.functor A)
          (Scheme.Modules.pullbackComp (Spec.map β) (Spec.map f)).inv) =
      Functor.whiskerRight
          (Scheme.Modules.pushforwardComp (Spec.map β) (Spec.map f)).hom
          (moduleSpecΓFunctor (R := A)) ≫
        Functor.whiskerRight
          (Scheme.Modules.pushforwardCongr (Spec.map_comp f β).symm).hom
          (moduleSpecΓFunctor (R := A)) ≫
        (affinePushforwardSectionsNatIso (f ≫ β)).hom ≫
        Functor.whiskerLeft (moduleSpecΓFunctor (R := B))
          (ModuleCat.restrictScalarsComp f.hom β.hom).hom := by
  exact (conjugate_comp_four
    (((tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
    ((tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β ≫ Spec.map f)))
    ((tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (f ≫ β))))
    ((ModuleCat.extendRestrictScalarsAdj (f ≫ β).hom).comp (tilde.adjunction (R := B)))
    (((ModuleCat.extendRestrictScalarsAdj f.hom).comp
      (ModuleCat.extendRestrictScalarsAdj β.hom)).comp (tilde.adjunction (R := B)))
    _ _ _ _).trans
      (congrArg₂ (fun x y => x ≫ y) (affinePullbackComp_inv_conjugate f β)
        (congrArg₂ (fun x y => x ≫ y) (affinePullbackCongr_inv_conjugate f β)
          (congrArg₂ (fun x y => x ≫ y) (affineTildePullbackIso_inv_conjugate (f ≫ β))
            (affineExtendScalarsComp_inv_conjugate f β))))

private theorem affinePushforwardSectionsNatIso_comp_nat
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    Functor.whiskerLeft (Scheme.Modules.pushforward (Spec.map β))
        (affinePushforwardSectionsNatIso f).hom ≫
      Functor.whiskerRight (affinePushforwardSectionsNatIso β).hom
        (ModuleCat.restrictScalars f.hom) =
    Functor.whiskerRight
        (Scheme.Modules.pushforwardComp (Spec.map β) (Spec.map f)).hom
        (moduleSpecΓFunctor (R := A)) ≫
      Functor.whiskerRight
        (Scheme.Modules.pushforwardCongr (Spec.map_comp f β).symm).hom
        (moduleSpecΓFunctor (R := A)) ≫
      (affinePushforwardSectionsNatIso (f ≫ β)).hom ≫
      Functor.whiskerLeft (moduleSpecΓFunctor (R := B))
        (ModuleCat.restrictScalarsComp f.hom β.hom).hom := by
  apply NatTrans.ext
  funext N
  exact affinePushforwardSectionsNatIso_comp f β N

/-- Equality of the inverse comparison paths, before passage to components. -/
theorem affineTildePullbackIso_comp_inv_nat
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) :
    Functor.whiskerLeft (ModuleCat.extendScalars f.hom) (affineTildePullbackIso β).inv ≫
      Functor.whiskerRight (affineTildePullbackIso f).inv
        (Scheme.Modules.pullback (Spec.map β)) =
    Functor.whiskerRight (ModuleCat.extendScalarsComp f.hom β.hom).inv (tilde.functor B) ≫
      (affineTildePullbackIso (f ≫ β)).inv ≫
      Functor.whiskerLeft (tilde.functor A)
        (Scheme.Modules.pullbackCongr (Spec.map_comp f β).symm).inv ≫
      Functor.whiskerLeft (tilde.functor A)
        (Scheme.Modules.pullbackComp (Spec.map β) (Spec.map f)).inv := by
  exact (conjugateEquiv
    (((tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)))
    (((ModuleCat.extendRestrictScalarsAdj f.hom).comp
      (ModuleCat.extendRestrictScalarsAdj β.hom)).comp (tilde.adjunction (R := B)))).injective
    ((affineTildePullbackIso_iterated_inv_conjugate f β).trans
      ((affinePushforwardSectionsNatIso_comp_nat f β).trans
        (affineTildePullbackIso_direct_inv_conjugate f β).symm))

end ArithCoh.RelativeCanonical
