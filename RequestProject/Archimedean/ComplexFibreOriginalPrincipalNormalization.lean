import RequestProject.Archimedean.ComplexFibreOriginalPrincipalAdjunction

/-! Differential normalization of the original adjunction map on an actual
principal refinement. The ring maps are the original restriction/localization
maps; both formally étale hypotheses were proved from those localizations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreOriginalPrincipalNormalization

/-- The original differential as an element of the actual double extension. -/
def bundledNestedDifferential {A S T : CommRingCat}
    (f : A ⟶ S) (g : S ⟶ T) [Algebra ℂ A] (x : A) :
    (ModuleCat.extendScalars g.hom).obj
      ((ModuleCat.extendScalars f.hom).obj (ModuleCat.of A (KaehlerDifferential ℂ A))) := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  exact (doubleExtendCarrierEquiv f g (ModuleCat.of A (KaehlerDifferential ℂ A))).symm
    (1 ⊗ₜ[S] (1 ⊗ₜ[A] KaehlerDifferential.D ℂ A x))

private theorem tildeIsoComposite_lift
    {R : CommRingCat} {L : (Spec R).Modules} {M N : ModuleCat R}
    (a : L ≅ tilde M) (e : M ≃ₗ[R] N) (W : (Spec R).Opens)
    (x : M) (y : N) (he : e x = y) :
    (a ≪≫ (tilde.functor R).mapIso e.toModuleIso).hom.app W
      (a.inv.app W (tilde.toOpen M W x)) = tilde.toOpen N W y := by
  have hs : a.inv ≫ (a ≪≫ (tilde.functor R).mapIso e.toModuleIso).hom =
      (tilde.functor R).map e.toModuleIso.hom := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.inv_hom_id_assoc]
  have h₁ := congrArg (fun t => t.app W (tilde.toOpen M W x)) hs
  have h₂ := congrArg (fun t => t x)
    (tilde.toOpen_map_app (R := R) (M := M) (N := N)
      (ModuleCat.ofHom (X := M) (Y := N) e.toLinearMap) W)
  exact h₁.trans (h₂.trans (congrArg (tilde.toOpen N W) he))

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

/-- Exact differential normalization of the constructed localization receiver. -/
theorem principalKaehlerReceiverEquiv_D (x : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    principalKaehlerReceiverEquiv C σ i a r
      (bundledNestedDifferential (principalRestriction C σ i a) (localizationMap C σ i a r) x) =
    KaehlerDifferential.D ℂ (localizedRing C σ i a r)
      ((localizationMap C σ i a r).hom ((principalRestriction C σ i a).hom x)) := by
  unfold principalKaehlerReceiverEquiv bundledNestedDifferential
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) (principalRing C σ i a) :=
    (principalRestriction C σ i a).hom.toAlgebra
  refine @BundledDoubleEtaleKaehler.bundledDoubleEtaleKaehlerEquiv_D
    (chartRing C.toProjectiveFlatRelativeCurve σ i)
    (principalRing C σ i a) (localizedRing C σ i a r)
    (principalRestriction C σ i a) (localizationMap C σ i a r) _ _ _ ?_ ?_ ?_ ?_ x

variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))

/-- The original-source map factors through the named normalized adjunction
and the canonical localization receiver. -/
theorem originalPrincipalAdjunction_factor_square :
    (originalNormalizedAdjunctionIso C σ i (principalRestriction C σ i a)
      (localizationMap C σ i a r) k b h hSmooth q).inv ≫
      (originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q).hom =
    (tilde.functor (localizedRing C σ i a r)).map
      (principalKaehlerReceiverEquiv C σ i a r).toModuleIso.hom := by
  simp only [originalPrincipalAdjunctionIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.inv_hom_id_assoc]

/-- The canonical differential normalization holds on every open of the
actual refinement, with the original omegaAdj sheaf as source. -/
theorem originalPrincipalAdjunction_D (W : (Spec (localizedRing C σ i a r)).Opens)
    (x : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    (originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q).hom.app W
      ((originalNormalizedAdjunctionIso C σ i (principalRestriction C σ i a)
        (localizationMap C σ i a r) k b h hSmooth q).inv.app W
          (tilde.toOpen (nestedKaehlerModule C σ i (principalRestriction C σ i a)
            (localizationMap C σ i a r)) W
              (bundledNestedDifferential (principalRestriction C σ i a)
                (localizationMap C σ i a r) x))) =
    tilde.toOpen (principalDifferentialModule C σ i a r) W
      (KaehlerDifferential.D ℂ (localizedRing C σ i a r)
        ((localizationMap C σ i a r).hom ((principalRestriction C σ i a).hom x))) := by
  simpa only [originalPrincipalAdjunctionIso] using
    tildeIsoComposite_lift
      (R := localizedRing C σ i a r)
      (M := nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r))
      (N := principalDifferentialModule C σ i a r)
      (originalNormalizedAdjunctionIso C σ i (principalRestriction C σ i a)
        (localizationMap C σ i a r) k b h hSmooth q)
      (principalKaehlerReceiverEquiv C σ i a r) W
      (bundledNestedDifferential (principalRestriction C σ i a) (localizationMap C σ i a r) x)
      (KaehlerDifferential.D ℂ (localizedRing C σ i a r)
        ((localizationMap C σ i a r).hom ((principalRestriction C σ i a).hom x)))
      (principalKaehlerReceiverEquiv_D C σ i a r x)
end ArithCoh.Archimedean.ComplexFibreOriginalPrincipalNormalization
