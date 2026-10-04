module

public import RequestProject.SerreLambda.ExtAffineSectionCoordinates

/-! The canonical two-chart restriction/pullback comparison and its actual additive-section components. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
universe u
variable {Y : Scheme.{u}} (M : Y.Modules)

/-- The literal presheaf restriction with its actual scalar action. -/
def actualSectionRestriction {U V : Y.Opens} (h : V ≤ U) :
    ModuleCat.of Γ(Y, U) Γ(M, U) ⟶
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(Y, V) Γ(M, V)) :=
  ModuleCat.homMk (M.presheaf.map (homOfLE h).op) (by
    intro r
    ext x
    exact (M.map_smul (homOfLE h) r x).symm)


@[simp] theorem actualSectionRestriction_apply {U V : Y.Opens} (h : V ≤ U)
    (x : Γ(M, U)) :
    actualSectionRestriction M h x = M.presheaf.map (homOfLE h).op x := rfl


omit M in
/-- The coordinate restriction Spec morphism is the actual open immersion
between the two canonical affine charts. -/
theorem affineSpecRestriction_isOpenImmersion {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE h).op)) := by
  haveI : IsOpenImmersion
      (Spec.map (Y.presheaf.map (homOfLE h).op) ≫ hU.fromSpec) := by
    rw [hU.map_fromSpec hV (homOfLE h).op]
    infer_instance
  exact IsOpenImmersion.of_comp _ hU.fromSpec


/-- The canonical restriction comparison uses only composition and the
actual affine-chart commuting triangle. -/
def affineSpecRestrictionIso {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    letI := affineSpecRestriction_isOpenImmersion hU hV h
    (M.restrict hU.fromSpec).restrict (Spec.map (Y.presheaf.map (homOfLE h).op)) ≅
      M.restrict hV.fromSpec := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  exact ((Scheme.Modules.restrictFunctorComp
      (Spec.map (Y.presheaf.map (homOfLE h).op)) hU.fromSpec).symm.app M) ≪≫
    (Scheme.Modules.restrictFunctorCongr (hU.map_fromSpec hV (homOfLE h).op)).app M


/-- The corresponding canonical pullback comparison, through the existing
restriction/pullback isomorphism. -/
def affineSpecPullbackRestrictionIso {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (Scheme.Modules.pullback (Spec.map (Y.presheaf.map (homOfLE h).op))).obj
        (M.restrict hU.fromSpec) ≅ M.restrict hV.fromSpec := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  exact (Scheme.Modules.restrictFunctorIsoPullback
      (Spec.map (Y.presheaf.map (homOfLE h).op))).symm.app (M.restrict hU.fromSpec) ≪≫
    affineSpecRestrictionIso M hU hV h


/-- The actual section map obtained from the restriction adjunction and the
canonical two-chart restriction comparison. -/
def affineSpecSectionRestriction {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj (M.restrict hU.fromSpec) ⟶
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).obj
        ((moduleSpecΓFunctor (R := Γ(Y, V))).obj (M.restrict hV.fromSpec)) := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  exact (moduleSpecΓFunctor (R := Γ(Y, U))).map
      ((Scheme.Modules.restrictAdjunction
        (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app (M.restrict hU.fromSpec) ≫
      (Scheme.Modules.pushforward (Spec.map (Y.presheaf.map (homOfLE h).op))).map
        (affineSpecRestrictionIso M hU hV h).hom) ≫
    (affinePushforwardSectionsNatIso (Y.presheaf.map (homOfLE h).op)).hom.app
      (M.restrict hV.fromSpec)


theorem affineSectionFunctor_map_forget {R : CommRingCat.{u}}
    {P Q : (Spec R).Modules} (k : P ⟶ Q) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map
      ((moduleSpecΓFunctor (R := R)).map k) = k.app ⊤ := rfl


theorem affinePushforwardSection_forget {R S : CommRingCat.{u}}
    (ρ : R ⟶ S) (N : (Spec S).Modules) :
    (forget₂ (ModuleCat R) AddCommGrpCat).map
      ((affinePushforwardSectionsNatIso ρ).hom.app N) = 𝟙 Γ(N, ⊤) := rfl


/-- An opaque outer-hom boundary for the actual canonical chart isomorphism. -/
theorem affineSpecRestrictionIso_hom {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    letI := affineSpecRestriction_isOpenImmersion hU hV h
    (affineSpecRestrictionIso M hU hV h).hom =
      ((Scheme.Modules.restrictFunctorComp
        (Spec.map (Y.presheaf.map (homOfLE h).op)) hU.fromSpec).inv.app M) ≫
      ((Scheme.Modules.restrictFunctorCongr
        (hU.map_fromSpec hV (homOfLE h).op)).hom.app M) := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  rfl


/-- The actual canonical chart isomorphism acts by equality transport on
sections of each open, as prescribed by restrictFunctorComp and congr. -/
theorem affineSpecRestrictionIso_hom_app {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (W : (Spec Γ(Y, V)).Opens) :
    letI := affineSpecRestriction_isOpenImmersion hU hV h
    (affineSpecRestrictionIso M hU hV h).hom.app W =
      M.presheaf.map (eqToHom (show hV.fromSpec ''ᵁ W =
        hU.fromSpec ''ᵁ (Spec.map (Y.presheaf.map (homOfLE h).op) ''ᵁ W) by
          simpa only [hU.map_fromSpec hV (homOfLE h).op] using
            (Scheme.Hom.comp_image (Spec.map (Y.presheaf.map (homOfLE h).op)) hU.fromSpec W))).op := by
  letI := affineSpecRestriction_isOpenImmersion hU hV h
  rw [affineSpecRestrictionIso_hom, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app, ← M.presheaf.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)



end ArithCoh.SerreLambda
