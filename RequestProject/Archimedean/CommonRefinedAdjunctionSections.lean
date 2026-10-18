import RequestProject.Archimedean.CommonAdjunctionAnalyticRefinement
import RequestProject.Archimedean.AffineModuleSectionComparison
import RequestProject.Archimedean.AffineTildePullbackUnitNormalization

/-! The original normalized adjunction on a common affine neighborhood, at
its actual section-module level. Both the pullback and Kähler comparisons
are the canonical ones induced by the constructed open-immersion ring map. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open scoped TensorProduct
namespace ArithCoh.Archimedean.CommonRefinedAdjunctionSections

/-- Canonical transport of an affine module presentation to sections of an
actual smaller affine open. The factorization is retained explicitly. -/
private def sectionRestrictionIso {X : Scheme.{u}} {T : CommRingCat.{u}}
    (L : X.Modules) (f : Spec T ⟶ X) [IsOpenImmersion f]
    (M : ModuleCat.{u} T) (J : L.restrict f ≅ tilde M)
    (W : X.Opens) (hW : IsAffineOpen W) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec) :
    (L.restrict W.ι).restrict hW.isoSpec.inv ≅
      tilde ((ModuleCat.extendScalars α.hom).obj M) :=
  ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).app L).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr hα.symm).app L ≪≫
    (Scheme.Modules.restrictFunctorComp (Spec.map α) f).app L ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map α)).mapIso J ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map α)).app (tilde M) ≪≫
    (affineTildePullbackIso α).app M

private def sectionExtensionIso {X : Scheme.{u}} {T : CommRingCat.{u}}
    (L : X.Modules) (f : Spec T ⟶ X) [IsOpenImmersion f]
    (M : ModuleCat.{u} T) (J : L.restrict f ≅ tilde M)
    (W : X.Opens) (hW : IsAffineOpen W) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec) :
    ModuleCat.of Γ(X,W) Γ(L,W) ≅ (ModuleCat.extendScalars α.hom).obj M := by
  let e := sectionRestrictionIso L f M J W hW α hα
  let eΓ := (moduleSpecΓFunctor (R := Γ(X,W))).mapIso e
  let e₀ := (originalAffineSectionsLinearIso L W hW).symm
  let e₁ := ((tilde.toTildeΓNatIso (R := Γ(X,W))).app
    ((ModuleCat.extendScalars α.hom).obj M)).symm
  exact e₀ ≪≫ eΓ ≪≫ e₁

/-- The formally étale comparison formed at the bundled ring origin. -/
private def singleEtaleKaehlerEquiv {T B : CommRingCat} (α : T ⟶ B)
    [Algebra ℂ T] [Algebra ℂ B] :
    letI : Algebra T B := α.hom.toAlgebra
    ∀ [IsScalarTower ℂ T B] [Algebra.FormallyEtale T B],
    (ModuleCat.extendScalars α.hom).obj (ModuleCat.of T (KaehlerDifferential ℂ T)) ≃ₗ[B]
      KaehlerDifferential ℂ B := by
  letI : Algebra T B := α.hom.toAlgebra
  intro _ _
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T B

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

/-- The actual original adjunction map on the section module of the common
open, with no supplied differential comparison. -/
def actualSectionDifferentialEquiv :
    Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W) ≃ₗ[
      Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)]
        KaehlerDifferential ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) := by
  let f := refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)
  let α := commonRefinementRingMap f W hW hRange
  let e : (ModuleCat.extendScalars α.hom).obj (principalDifferentialModule C σ i a r) ≃ₗ[
      Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)]
        KaehlerDifferential ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) := by
    refine @singleEtaleKaehlerEquiv (localizedRing C σ i a r)
      Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) α _ _ ?_ ?_
    · exact commonRefinementScalarTower f W hW hRange
        (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    · exact commonRefinementRingMap_formallyEtale f W hW hRange
  exact (sectionExtensionIso
    (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) f
    (principalDifferentialModule C σ i a r)
    (originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q) W hW α
    (commonRefinementRingMap_spec_comp f W hW hRange)).toLinearEquiv.trans e

variable {V : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens}
variable (A : ModuleTrivialOn (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) V)
variable (hFrame : W ≤ V)

/-- The actual original frame, transported through the constructed adjunction.
Its value at one is the regular differential that defines the local κ. -/
def actualFrameDifferentialEquiv :
    Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) ≃ₗ[
      Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)]
        KaehlerDifferential ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  (A.e W hFrame).symm.trans
    (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange)

/-- Every original section retains its actual frame coordinate. -/
theorem actualSectionDifferentialEquiv_frameCoordinates
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),W)) :
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange s =
      actualFrameDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange A hFrame
        (A.e W hFrame s) := by
  simp only [actualFrameDifferentialEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

end ArithCoh.Archimedean.CommonRefinedAdjunctionSections
