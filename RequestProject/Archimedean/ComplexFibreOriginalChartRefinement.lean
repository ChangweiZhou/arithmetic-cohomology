import RequestProject.Archimedean.PrincipalConormalRefinement
import RequestProject.Archimedean.ComplexFibreExtendedConormal
import RequestProject.Archimedean.RefinedOriginalConormalFrames

/-! Every point of an actual affine refinement of the complex fibre admits a
further principal refinement factoring through an original conormal chart.
The additional localization is explicit, as is its composite affine map. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]

/-- The actual original conormal cover can always be reached after one further
principal localization. No containment of the initial complex chart is assumed. -/
theorem complexFibre_exists_originalConormal_refinement
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (i : Fin (C.dimension + 1)) {T : CommRingCat}
    (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T) (q : Spec T) :
    ∃ (k : C.regularImmersion.ι) (r : T)
      (q' : Spec (CommRingCat.of (Localization.Away r)))
      (a : Spec (CommRingCat.of (Localization.Away r)) ⟶ (conormalCover C k).toScheme),
      let ℓ := Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away r)))
      ℓ q' = q ∧
      refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (f ≫ CommRingCat.ofHom (algebraMap T (Localization.Away r))) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι := by
  have hcover : (⨆ k, conormalCover C k) = ⊤ := C.regularImmersion.cover
  obtain ⟨k, r, q', b, hpoint, _, hfactor⟩ :=
    exists_principalLocalization_opens_refinement (conormalCover C) hcover
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)
      (complexFibreι C.toProjectiveFlatRelativeCurve σ) q
  refine ⟨k, r, q', b ≫ CategoryTheory.Limits.pullback.snd _ _, hpoint, ?_⟩
  simpa only [refinedChartMap, Spec.map_comp, Category.assoc] using hfactor.symm

end ArithCoh.Archimedean
