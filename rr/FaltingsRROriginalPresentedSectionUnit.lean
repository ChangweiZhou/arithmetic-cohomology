import FaltingsRROriginalAdjunctionPointReceiver
import RequestProject.Archimedean.CommonRefinedAdjunctionSections

/-! SOURCE ONLY / UNCOMPILED. A unit readback for the already constructed
sectionExtensionIso. Its source is the restriction of an actual section on
the actual open immersion. No point is treated as an open immersion. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open scoped TensorProduct ChangeOfRings
local macro "presentedSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.CommonRefinedAdjunctionSections
    (`ArithCoh.Archimedean.CommonRefinedAdjunctionSections ++ n.getId.eraseMacroScopes))
local macro "presentedUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnit
    (`ArithCoh.Archimedean.H1BaseChange ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Restriction of the literal top section on an actual open immersion. -/
def originalRRPresentedSection {X : Scheme.{0}} {T : CommRingCat.{0}}
    (L : X.Modules) (u : Spec T ⟶ X) [IsOpenImmersion u]
    (W : X.Opens) (hRange : W ≤ u.opensRange) (s : Γ(L.restrict u,⊤)) : Γ(L,W) :=
  L.presheaf.map (homOfLE (by
    simpa only [Scheme.Hom.image_top_eq_opensRange] using hRange)).op
      ((L.restrictAppIso u ⊤).hom s)

private theorem tilde_pullback_unit_top {T U : CommRingCat.{0}}
    (α : T ⟶ U) (M : ModuleCat T) (m : M) :
    ((affineTildePullbackIso α).hom.app M).app ⊤
      ((presentedUnit% unitTop) (Spec.map α) (tilde M) ⊤ le_top
        (tilde.toOpen M ⊤ m)) =
      tilde.toOpen ((ModuleCat.extendScalars α.hom).obj M) ⊤
        ((1:U) ⊗ₜ[T,α.hom] m) := by
  rw [← presentedUnit% affinePullbackSectionsUnit_eq_unitTop]
  exact ConcreteCategory.congr_hom (affineTildePullbackIso_unit α M) m

/-- The original restriction/tilde presentation sends its own actual top
section to the original scalar-extension unit. The equality hJ is consumed
locally from the concrete factor map, never retained as a final premise. -/
theorem originalRRPresentedSection_extension
    {X : Scheme.{0}} {T : CommRingCat.{0}}
    (L : X.Modules) (u : Spec T ⟶ X) [IsOpenImmersion u]
    (M : ModuleCat T) (J : L.restrict u ≅ tilde M)
    (W : X.Opens) (hW : IsAffineOpen W) (hRange : W ≤ u.opensRange)
    (α : T ⟶ Γ(X,W)) [IsOpenImmersion (Spec.map α)]
    (hα : Spec.map α ≫ u = hW.fromSpec)
    (s : Γ(L.restrict u,⊤)) (m : M)
    (hJ : J.hom.app ⊤ s = tilde.toOpen M ⊤ m) :
    ((presentedSections% sectionExtensionIso) L u M J W hW α hα).hom
      (originalRRPresentedSection L u W hRange s) =
      ((1:Γ(X,W)) ⊗ₜ[T,α.hom] m) := by
  apply (tilde.isoTop ((ModuleCat.extendScalars α.hom).obj M)).toLinearEquiv.injective
  let e := (presentedSections% sectionRestrictionIso) L u M J W hW α hα
  change e.hom.app ⊤
      ((originalAffineSectionsLinearIso L W hW).inv
        (originalRRPresentedSection L u W hRange s)) =
    tilde.toOpen ((ModuleCat.extendScalars α.hom).obj M) ⊤
      ((1:Γ(X,W)) ⊗ₜ[T,α.hom] m)
  let sα : Γ((L.restrict u).restrict (Spec.map α),⊤) :=
    (L.restrict u).presheaf.map (homOfLE le_top).op s
  have hrest :
      (((Scheme.Modules.restrictFunctorComp (Spec.map α) u).hom.app L).app ⊤
        (((Scheme.Modules.restrictFunctorCongr hα.symm).hom.app L).app ⊤
          (((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).inv.app L).app ⊤
            ((originalAffineSectionsLinearIso L W hW).inv
              (originalRRPresentedSection L u W hRange s))))) = sα := by
    simp only [Iso.trans_hom,Iso.symm_hom,
      Functor.mapIso_hom,Scheme.Modules.restrictFunctorComp_hom_app_app,
      Scheme.Modules.restrictFunctorComp_inv_app_app,
      Scheme.Modules.restrictFunctorCongr_hom_app_app,
      originalRRPresentedSection,originalAffineSectionsLinearIso,
      Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,sα,
      ← Functor.map_comp]
    congr 1
  have hnat :
      ((Scheme.Modules.restrictFunctor (Spec.map α)).map J.hom).app ⊤ sα =
        (tilde M).presheaf.map (homOfLE le_top).op (J.hom.app ⊤ s) := by
    exact ConcreteCategory.congr_hom
      (J.hom.mapPresheaf.naturality (homOfLE le_top).op) s
  have hunit :
      ((Scheme.Modules.restrictFunctorIsoPullback (Spec.map α)).hom.app
        (tilde M)).app ⊤
          ((tilde M).presheaf.map (homOfLE le_top).op (J.hom.app ⊤ s)) =
      (presentedUnit% unitTop) (Spec.map α) (tilde M) ⊤ le_top
        (J.hom.app ⊤ s) := by
    have hu := congrArg (fun z => z.app ⊤ (J.hom.app ⊤ s))
      (originalRestrictPullback_unit (Spec.map α) (tilde M))
    simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
      Scheme.Modules.restrictAdjunction_unit_app_app,
      presentedUnit% unitTop,Scheme.Hom.preimage_top,Functor.map_id] using hu
  dsimp only [e,presentedSections% sectionRestrictionIso,Iso.trans_hom,
    Iso.symm_hom,Functor.mapIso_hom]
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  rw [hrest,hnat,hunit,hJ]
  exact tilde_pullback_unit_top α M m

/-- The original pullback unit on the packet, restricted to W, is exactly
its original pullback unit on W. Only open restriction is used here. -/
theorem originalRRPresentedSection_arithmetic_unit
    {X Y : Scheme.{0}} {T : CommRingCat.{0}}
    (π : X ⟶ Y) (F : Y.Modules) (u : Spec T ⟶ X) [IsOpenImmersion u]
    (V : Y.Opens) (hu : ⊤ ≤ (u ≫ π) ⁻¹ᵁ V)
    (W : X.Opens) (hRange : W ≤ u.opensRange)
    (hW : W ≤ π ⁻¹ᵁ V) (s : Γ(F,V)) :
    originalRRPresentedSection ((Scheme.Modules.pullback π).obj F) u W hRange
      (((Scheme.Modules.restrictFunctorIsoPullback u).inv.app
        ((Scheme.Modules.pullback π).obj F)).app ⊤
          (((Scheme.Modules.pullbackComp u π).inv.app F).app ⊤
            ((presentedUnit% unitTop) (u ≫ π) F V hu s))) =
      ((Scheme.Modules.pullback π).obj F).presheaf.map (homOfLE hW).op
        (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app F).app V s) := by
  rw [presentedUnit% unitTop_comp,presentedUnit% unitTop_map,
    originalRestrictPullback_unit_section]
  unfold originalRRPresentedSection
  change (((Scheme.Modules.pullback π).obj F).presheaf.map _ ≫
    ((Scheme.Modules.pullback π).obj F).presheaf.map _ ≫
    ((Scheme.Modules.pullback π).obj F).presheaf.map _) _ = _
  simp only [← Functor.map_comp]
  congr 2

/-- Point specialization of the SAME restricted arithmetic unit. This is
also the exact normalization of the inverse pullbackComp in OmegaPoint. -/
theorem originalRRPresentedSection_arithmetic_point
    {X Y : Scheme.{0}} {T : CommRingCat.{0}}
    (π : X ⟶ Y) (F : Y.Modules) (u : Spec T ⟶ X) [IsOpenImmersion u]
    (V : Y.Opens) (hu : ⊤ ≤ (u ≫ π) ⁻¹ᵁ V)
    (W : X.Opens) (hRange : W ≤ u.opensRange)
    (hW : W ≤ π ⁻¹ᵁ V) (s : Γ(F,V))
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (hq : Set.range q ⊆ (W:Set X)) :
    geometricComplexPointSection ((Scheme.Modules.pullback π).obj F) q W hq
      (originalRRPresentedSection ((Scheme.Modules.pullback π).obj F) u W hRange
        (((Scheme.Modules.restrictFunctorIsoPullback u).inv.app
          ((Scheme.Modules.pullback π).obj F)).app ⊤
            (((Scheme.Modules.pullbackComp u π).inv.app F).app ⊤
              ((presentedUnit% unitTop) (u ≫ π) F V hu s)))) =
    ((Scheme.Modules.pullbackComp q π).inv.app F).app ⊤
      ((presentedUnit% unitTop) (q ≫ π) F V
        (fun x _ => hW (hq ⟨x,rfl⟩)) s) := by
  rw [originalRRPresentedSection_arithmetic_unit π F u V hu W hRange hW s,
    geometricComplexPointSection_restrict]
  exact ((presentedUnit% unitTop_comp) q π F V
    (fun x _ => hW (hq ⟨x,rfl⟩)) s).symm

end ArithCoh.Faltings.RiemannRochConstruction
