import RequestProject.Archimedean.ComplexFibreLocalAdjunctionChart

/-! The produced intrinsic adjunction chart is over the original complex base.
Its structure morphism is the spectrum of precisely the composed scalar map
used by the local Kähler comparison. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

 theorem complexFibreLocalAdjunctionChartMap_over
    (i : Fin (C.dimension + 1))
    (a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
    (r : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)) :
    let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
    let T := Localization (Submonoid.powers r)
    letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
    letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
    complexFibreLocalAdjunctionChartMap C σ i a r ≫ complexFibreMap C σ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
  dsimp only
  unfold complexFibreLocalAdjunctionChartMap
  rw [Category.assoc, ← spec_affineSectionScalarMap]
  rw [← Spec.map_comp]
  rfl

end ArithCoh.Archimedean
