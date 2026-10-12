import RequestProject.Archimedean.ComplexFibreOriginalAmbientBasis
import RequestProject.Archimedean.ComplexFibreOriginalSmoothConormal
import Mathlib.RingTheory.Finiteness.Projective

/-!
The actual original conormal module is finite projective on every standard
ambient chart. Both inputs are constructed: its original ambient module has
a finite basis, and smoothness of the original complex fibre supplies the
retraction of the literal original differential. No projectivity, splitting,
rank or scalar-action comparison is an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "gY" =>
  pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)
local notation "gX" => complexFibreMap C σ
local notation "i" => complexFibreProjectiveEmbedding C σ
local notation "hi" => complexFibreProjectiveEmbedding_base C σ
local instance originalConormalProjectiveClosed : IsClosedImmersion i :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

/-- The actual conormal module is a finite projective direct summand of the
constructed original ambient free module. -/
theorem complexFibreOriginalConormal_finite_projective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (j : Fin (C.dimension + 1)) :
    let U := complexProjectiveAmbientChartOpen C σ j
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ, U) := (gY).sectionsAlgebra U
    letI : Algebra ℂ Γ(complexFibre C σ, i ⁻¹ᵁ U) := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U
      (complexProjectiveAmbientChart_isAffine C σ j)
    Module.Finite Γ(complexFibre C σ, i ⁻¹ᵁ U) P.Cotangent ∧
      Module.Projective Γ(complexFibre C σ, i ⁻¹ᵁ U) P.Cotangent := by
  let U := complexProjectiveAmbientChartOpen C σ j
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ, U) := (gY).sectionsAlgebra U
  letI : Algebra ℂ Γ(complexFibre C σ, i ⁻¹ᵁ U) := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U
    (complexProjectiveAmbientChart_isAffine C σ j)
  obtain ⟨b⟩ := complexFibreOriginalCotangentSpace_exists_basis C σ j
  letI : Module.Finite Γ(complexFibre C σ, i ⁻¹ᵁ U) P.CotangentSpace :=
    Module.Finite.of_basis b
  letI : Module.Projective Γ(complexFibre C σ, i ⁻¹ᵁ U) P.CotangentSpace :=
    Module.Projective.of_basis b
  letI := complexFibreOriginalPreimageSection_smooth C σ hSmooth U
    (complexProjectiveAmbientChart_isAffine C σ j)
  let l := quotientSmoothCotangentRetraction P
  have hl : Function.Surjective l.val := by
    intro x
    exact ⟨P.cotangentComplex x, LinearMap.congr_fun l.property x⟩
  exact ⟨Module.Finite.of_surjective l.val hl,
    Module.Projective.of_split P.cotangentComplex l.val l.property⟩

end ArithCoh.Archimedean
