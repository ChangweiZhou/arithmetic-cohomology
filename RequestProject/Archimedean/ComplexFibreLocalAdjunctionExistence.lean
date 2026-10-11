import RequestProject.Archimedean.ComplexFibreCommonCotangentFrames
import RequestProject.Archimedean.ComplexFibreLocalizedAdjunction

/-! Every point of an original smooth complex-curve chart has an actual
principal refinement on which the genuine cotangent sequence produces
conormal determinant adjunction. The original ambient exterior degree is
proved from the two actual bases, and no local frame or splitting is assumed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance localAdjunctionExistenceSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 def complexFibreDoubleAdjunctionType (i : Fin (C.dimension + 1))
    (S T : Type*) [CommRing S] [CommRing T]
    [Algebra Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) S] [Algebra S T]
    (n d : ℕ) : Type _ :=
    let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
    let P := complexFibreCoordinatePolynomialExtension C σ i
    (Module.Dual T (ExteriorAlgebra.exteriorPower T n
      (T ⊗[S] (S ⊗[A] P.Cotangent))) ⊗[T]
      ExteriorAlgebra.exteriorPower T d (T ⊗[S] (S ⊗[A] P.CotangentSpace))) ≃ₗ[T]
      (T ⊗[S] (S ⊗[A] KaehlerDifferential ℂ A))

 theorem complexFibre_exists_localTensorAdjunction
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin (C.dimension + 1)) (x : complexFibre C σ)
    (hx : x ∈ complexFibreCurveChartOpen C σ i) :
    ∃ a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i),
      x ∈ (complexFibre C σ).basicOpen a ∧
      let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
      letI : Algebra A S :=
        (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
      ∃ p : PrimeSpectrum S,
        ((complexFibreCurveChart_isAffineOpen C σ i).basicOpen a).fromSpec p = x ∧
        ∃ r : S, r ∉ p.asIdeal ∧ ∃ n : ℕ, n + 1 = C.dimension ∧
          Nonempty (complexFibreDoubleAdjunctionType C σ i S
            (Localization (Submonoid.powers r)) n C.dimension) := by
  obtain ⟨a, hxa, hframes⟩ :=
    complexFibre_exists_commonCotangentFrames C σ hSmooth i x hx
  let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  letI : Algebra A S :=
    (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
  obtain ⟨p, hp, r, hr, n, hb, hq⟩ := hframes
  let T := Localization (Submonoid.powers r)
  let P := complexFibreCoordinatePolynomialExtension C σ i
  obtain ⟨b⟩ := hb
  obtain ⟨q⟩ := hq
  refine ⟨a, hxa, p, hp, r, hr, n, ?_⟩
  have hle : Submonoid.powers r ≤ p.asIdeal.primeCompl := Submonoid.powers_le.mpr hr
  letI : Nontrivial T :=
    (IsLocalization.toLocalizationMap (Submonoid.powers r) T).nontrivial
      (fun h => (hle h) p.asIdeal.zero_mem)
  let E := complexFibreDoubleCotangentSplitting C σ hSmooth i S T
  have B0 : Module.Basis (Fin C.dimension) A P.CotangentSpace := by
    dsimp only [P, complexFibreCoordinatePolynomialExtension]
    exact complexFibreCotangentAmbientBasis C σ i
  let B : Module.Basis (Fin C.dimension) T
      (T ⊗[S] (S ⊗[A] P.CotangentSpace)) :=
    Algebra.TensorProduct.basis T
      (Algebra.TensorProduct.basis S B0)
  have hd : n + 1 = C.dimension := conormalAdaptedBasis_card b q E.val B
  refine ⟨hd, ?_⟩
  let F : ℕ → Type _ := complexFibreDoubleAdjunctionType C σ i S T n
  have hJ : Nonempty (F (n + 1)) :=
    ⟨complexFibreLocalizedTensorAdjunction C σ hSmooth i S T b q⟩
  exact (congrArg (fun d => Nonempty (F d)) hd).mp hJ

end ArithCoh.Archimedean
