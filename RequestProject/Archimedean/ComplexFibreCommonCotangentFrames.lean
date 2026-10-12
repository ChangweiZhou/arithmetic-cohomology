import RequestProject.Archimedean.AffinePrincipalKaehlerTensorBasis
import RequestProject.Archimedean.FiniteProjectivePrincipalTensorBasis
import RequestProject.Archimedean.ComplexFibreConormalFiniteProjective
import Mathlib.RingTheory.TensorProduct.Finite

/-! Common conormal and rank-one quotient frames are produced near each
original scheme point. First choose a genuine principal Kähler chart and
then a principal conormal neighborhood through its actual spectrum point.
Both final bases live in the literal twice-base-changed cotangent sequence. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance commonCotangentSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 theorem complexFibre_exists_commonCotangentFrames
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
        ∃ r : S, r ∉ p.asIdeal ∧ ∃ n : ℕ,
          Nonempty (Module.Basis (Fin n) (Localization (Submonoid.powers r))
            (Localization (Submonoid.powers r) ⊗[S]
              (S ⊗[A] (complexFibreCoordinatePolynomialExtension C σ i).Cotangent))) ∧
          Nonempty (Module.Basis (Fin 1) (Localization (Submonoid.powers r))
            (Localization (Submonoid.powers r) ⊗[S]
              (S ⊗[A] KaehlerDifferential ℂ A))) := by
  let U := complexFibreCurveChartOpen C σ i
  have hU : IsAffineOpen U := complexFibreCurveChart_isAffineOpen C σ i
  obtain ⟨a, hxa, ⟨q⟩⟩ := exists_affine_principalKaehlerTensorBasis
    (complexFibreMap C σ) (complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth)
    U hU x hx
  refine ⟨a, hxa, ?_⟩
  let A := Γ(complexFibre C σ, U)
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  letI : Algebra A S :=
    (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
  have hW := hU.basicOpen a
  have hxrange : x ∈ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    exact hxa
  obtain ⟨p, hp⟩ := hxrange
  refine ⟨p, hp, ?_⟩
  let N := (complexFibreCoordinatePolynomialExtension C σ i).Cotangent
  letI : Module.Finite A N := (complexFibreCoordinateConormal_finite_projective C σ hSmooth i).1
  letI : Module.Projective A N := (complexFibreCoordinateConormal_finite_projective C σ hSmooth i).2
  letI : Module.Finite S (S ⊗[A] N) := inferInstance
  letI : Module.Projective S (S ⊗[A] N) := inferInstance
  exact finiteProjective_rankOne_exists_common_principal_bases (N := S ⊗[A] N) p q

end ArithCoh.Archimedean
