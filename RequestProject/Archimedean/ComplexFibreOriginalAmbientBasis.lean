import RequestProject.Archimedean.ComplexProjectiveAmbientPolynomial
import RequestProject.Archimedean.KaehlerBasisAlgEquiv
import RequestProject.Archimedean.OriginalClosedImmersionAffineExtension

/-!
The actual ambient section algebra carries a differential basis of size
`C.dimension` with its original structural complex scalar action. Base change
along the actual closed immersion gives a basis of the original extension's
cotangent space. No coordinate equivalence or rank assertion is supplied.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "gY" =>
  pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)
local notation "gX" => complexFibreMap C σ
local notation "i" => complexFibreProjectiveEmbedding C σ
local notation "hi" => complexFibreProjectiveEmbedding_base C σ

local instance originalAmbientBasisClosed : IsClosedImmersion i :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

/-- Literal universal differentials of the actual pulled-back chart coordinates
form a basis over the original ambient section ring. -/
theorem complexFibreOriginalAmbientSection_exists_basis
    (j : Fin (C.dimension + 1)) :
    let U := complexProjectiveAmbientChartOpen C σ j
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ, U) := (gY).sectionsAlgebra U
    ∃ b : Module.Basis (Fin C.dimension) Γ(complexProjectiveAmbient C σ, U)
        (KaehlerDifferential ℂ Γ(complexProjectiveAmbient C σ, U)),
      ∀ a, b a = KaehlerDifferential.D ℂ Γ(complexProjectiveAmbient C σ, U)
        ((complexProjectiveAmbientProjection C σ).app
          (standardOpen (𝓞 K) C.dimension j)
          (coordinateSection (𝓞 K) C.dimension j (j.succAbove a))) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension j)
  let U := complexProjectiveAmbientChartOpen C σ j
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ, U) := (gY).sectionsAlgebra U
  obtain ⟨b, hb⟩ := exists_kaehlerBasis_of_algEquiv
    (complexProjectiveAmbientPolynomialAlgEquiv C σ j)
    (fun a : Fin C.dimension => (MvPolynomial.X a : MvPolynomial (Fin C.dimension) ℂ))
    (KaehlerDifferential.mvPolynomialBasis ℂ (Fin C.dimension))
    (fun a => KaehlerDifferential.mvPolynomialBasis_apply _ _ a)
  refine ⟨b, ?_⟩
  intro a
  rw [hb, complexProjectiveAmbientPolynomialAlgEquiv_X]

/-- Scalar extension of the proved original ambient basis gives a basis of
`P.CotangentSpace` for the literal original closed-immersion extension. -/
theorem complexFibreOriginalCotangentSpace_exists_basis
    (j : Fin (C.dimension + 1)) :
    let U := complexProjectiveAmbientChartOpen C σ j
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ, U) := (gY).sectionsAlgebra U
    letI : Algebra ℂ Γ(complexFibre C σ, i ⁻¹ᵁ U) := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U
      (complexProjectiveAmbientChart_isAffine C σ j)
    Nonempty (Module.Basis (Fin C.dimension)
      Γ(complexFibre C σ, i ⁻¹ᵁ U) P.CotangentSpace) := by
  let U := complexProjectiveAmbientChartOpen C σ j
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ, U) := (gY).sectionsAlgebra U
  letI : Algebra ℂ Γ(complexFibre C σ, i ⁻¹ᵁ U) := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U
    (complexProjectiveAmbientChart_isAffine C σ j)
  obtain ⟨b, _⟩ := complexFibreOriginalAmbientSection_exists_basis C σ j
  let b' : Module.Basis (Fin C.dimension) P.Ring (KaehlerDifferential ℂ P.Ring) := b
  exact ⟨Algebra.TensorProduct.basis (R := P.Ring) Γ(complexFibre C σ, i ⁻¹ᵁ U) b'⟩

end ArithCoh.Archimedean
