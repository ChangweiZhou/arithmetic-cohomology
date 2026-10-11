import RequestProject.Archimedean.ComplexFibrePrincipalKaehlerComparison

/-! Local adjunction targets the actual Kähler module of the final original
principal chart. The neighborhood, ranks, and comparison maps are produced. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance intrinsicLocalAdjunctionSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 def complexFibreIntrinsicAdjunctionType (i : Fin (C.dimension + 1))
    (S T : Type*) [CommRing S] [CommRing T]
    [Algebra Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) S]
    [Algebra S T] [Algebra ℂ T] (n : ℕ) : Type _ :=
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let P := complexFibreCoordinatePolynomialExtension C σ i
    (Module.Dual T (ExteriorAlgebra.exteriorPower T n
      (T ⊗[S] (S ⊗[A] P.Cotangent))) ⊗[T]
      ExteriorAlgebra.exteriorPower T C.dimension
        (T ⊗[S] (S ⊗[A] P.CotangentSpace))) ≃ₗ[T] KaehlerDifferential ℂ T

 theorem complexFibre_exists_intrinsicLocalAdjunction
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) (x : complexFibre C σ)
    (hx : x ∈ complexFibreCurveChartOpen C σ i) :
    ∃ a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i),
      x ∈ (complexFibre C σ).basicOpen a ∧
      let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
      letI : Algebra A S :=
        (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
      letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
      ∃ p : PrimeSpectrum S,
        ((complexFibreCurveChart_isAffineOpen C σ i).basicOpen a).fromSpec p = x ∧
        ∃ r : S, r ∉ p.asIdeal ∧ ∃ n : ℕ, n + 1 = C.dimension ∧
          let T := Localization (Submonoid.powers r)
          letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
          Nonempty (complexFibreIntrinsicAdjunctionType C σ i S T n) := by
  obtain ⟨a, hxa, hlocal⟩ :=
    complexFibre_exists_localTensorAdjunction C σ hSmooth i x hx
  let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  letI : Algebra A S :=
    (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
  letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
  obtain ⟨p, hp, r, hr, n, hd, ⟨J⟩⟩ := hlocal
  let T := Localization (Submonoid.powers r)
  letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
  refine ⟨a, hxa, p, hp, r, hr, n, hd, ?_⟩
  exact ⟨J.trans (complexFibrePrincipalKaehlerComparison C σ i a r)⟩

end ArithCoh.Archimedean
