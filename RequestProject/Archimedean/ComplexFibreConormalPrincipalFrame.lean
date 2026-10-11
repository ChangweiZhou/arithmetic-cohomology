import RequestProject.Archimedean.ComplexFibreConormalPrincipalBasis
import RequestProject.Archimedean.PrincipalTildeBasisFrame

/-! Produced principal-neighborhood frames of the original global complex
conormal sheaf. The free sheaf comparison is transported through the proved
original conormal model, rather than assumed as a frame premise. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance conormalPrincipalFrameSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 def complexFibreOriginalConormalEmbeddingIso (i : Fin (C.dimension + 1)) :
    (immersionConormalSheaf (complexFibreProjectiveEmbedding C σ)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      tilde (ModuleCat.of Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
        (complexFibreEmbeddingExtension C σ i).Cotangent) :=
  complexFibreOriginalConormalPolynomialIso C σ i ≪≫
    (tilde.functor Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)).mapIso
      (complexFibreConormalCoordinateEquiv C σ i).toModuleIso

 theorem complexFibreOriginalConormal_exists_principal_frame
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1))
    (p : PrimeSpectrum Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)) :
    ∃ (r : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)),
      r ∉ p.asIdeal ∧ ∃ n : ℕ,
      Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
          (Localization (Submonoid.powers r)))))).obj
        ((immersionConormalSheaf (complexFibreProjectiveEmbedding C σ)).restrict
          (complexFibreCurveChart_isAffineOpen C σ i).fromSpec) ≅
        SheafOfModules.free (R := (Spec (CommRingCat.of
          (Localization (Submonoid.powers r)))).ringCatSheaf) (Fin n)) := by
  obtain ⟨r, hr, n, ⟨b⟩⟩ :=
    complexFibreEmbeddingConormal_exists_principal_basis C σ hSmooth i p
  refine ⟨r, hr, n, ⟨?_⟩⟩
  exact (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (Localization (Submonoid.powers r)))))).mapIso
        (complexFibreOriginalConormalEmbeddingIso C σ i) ≪≫
    principalTildeBasisFrame _
      (ModuleCat.of Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
        (complexFibreEmbeddingExtension C σ i).Cotangent) r b

end ArithCoh.Archimedean
