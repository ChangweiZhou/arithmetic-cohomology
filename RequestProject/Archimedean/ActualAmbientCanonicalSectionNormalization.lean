import RequestProject.Archimedean.ActualAmbientCanonicalSectionBridge

/-! The actual original differential bridge is normalized by its original
global canonical isomorphism and its genuine geometric pullback unit. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.ActualAmbientCanonicalSectionBridge
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ActualAmbientCanonicalSectionNormalization

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
variable [IsOpenImmersion (Spec.map f)]

/-- The pre-existing original ambient frame is precisely the original chart
projection on the common actual pullback. -/
theorem originalAmbientPullbackIso_inv_frame :
    (originalAmbientPullbackIso C σ i f).inv ≫
      (refinedOriginalAmbientFrame C σ i f).hom =
    pullbackRestrictedProjection (standardOpen (𝓞 K) C.dimension i)
      (refinedOriginalAmbientChartMap C σ i f) (omegaPN (𝓞 K) C.dimension)
      (PNTwist_restrict (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1)) i).hom := by
  simp only [originalAmbientPullbackIso, refinedOriginalAmbientFrame,
    pullbackRestrictedProjection, Iso.trans_inv, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The actual bridge on every original input has its literal original
canonical coordinate pulled back by the actual ring map. -/
theorem actualAmbientCanonicalBridge_coordinate (x : originalTopDifferentialModule C i) :
    (refinedOriginalAmbientFrame C σ i f).hom.app ⊤
      ((actualAmbientCanonicalBridge C σ i f).app ⊤
        (tilde.toOpen (actualOriginalTopDifferentialModule C σ i f) ⊤
          ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
            (actualOriginalChartScalarMap C σ i f).hom] x))) =
      (originalAmbientMap C σ i f).appLE (standardOpen (𝓞 K) C.dimension i) ⊤
        (originalAmbientMap_top C σ i f)
        (twistChartSections (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1)) i le_rfl
          (originalCanonicalSectionMap C i x)) := by
  rw [actualAmbientCanonicalBridge_one_tmul]
  have hc := congrArg
    (fun q => q.app ⊤
      (canonicalPullbackSection (originalAmbientMap C σ i f)
        (omegaPN (𝓞 K) C.dimension) (standardOpen (𝓞 K) C.dimension i)
        (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x)))
    (originalAmbientPullbackIso_inv_frame C σ i f)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hc
  rw [hc]
  exact pullbackRestrictedChart_sectionTop (standardOpen (𝓞 K) C.dimension)
    (coordinatePowerCocycle (𝓞 K) C.dimension (-((C.dimension : ℤ) + 1))) i
    (refinedOriginalAmbientChartMap C σ i f) (standardOpen (𝓞 K) C.dimension i)
    le_rfl (originalAmbientMap_top C σ i f) (originalCanonicalSectionMap C i x)

/-- The genuine signed original differential generator becomes the actual
original ambient frame unit. This is a theorem, not the definition of β. -/
theorem actualAmbientCanonicalBridge_signed_generator :
    (actualAmbientCanonicalBridge C σ i f).app ⊤
      (tilde.toOpen (actualOriginalTopDifferentialModule C σ i f) ⊤
        ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
          (actualOriginalChartScalarMap C σ i f).hom]
            originalSignedTopDifferential C i)) =
      (refinedOriginalAmbientFrame C σ i f).inv.app ⊤ (1 : Γ(Spec T, ⊤)) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((refinedOriginalAmbientFrame C σ i f).hom.app ⊤)).1
  rw [actualAmbientCanonicalBridge_coordinate, originalCanonicalSectionMap_signed]
  change _ = (refinedOriginalAmbientFrame C σ i f).hom.app ⊤
    ((refinedOriginalAmbientFrame C σ i f).inv.app ⊤ (1 : Γ(Spec T, ⊤)))
  have he := congrArg (fun q => q.app ⊤ (1 : Γ(Spec T, ⊤)))
    (refinedOriginalAmbientFrame C σ i f).inv_hom_id
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app] at he
  rw [he]
  change (originalAmbientMap C σ i f).appLE (standardOpen (𝓞 K) C.dimension i) ⊤
    (originalAmbientMap_top C σ i f)
    ((twistChartSections (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ)) i le_rfl)
      ((twistChartSections (𝓞 K) C.dimension (-((C.dimension + 1 : ℕ) : ℤ)) i le_rfl).symm 1)) = 1
  rw [LinearEquiv.apply_symm_apply, map_one]

end ArithCoh.Archimedean.ActualAmbientCanonicalSectionNormalization
