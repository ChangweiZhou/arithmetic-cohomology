import RequestProject.Archimedean.ComplexFibreOriginalConormalMono
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The actual original conormal differential and relative Kähler projection
form a short exact sequence on the original smooth complex fibre. Both maps
are the original geometric morphisms, and exactness is constructed from the
checked original cokernel and smooth-fibre monomorphism. No exactness datum,
frame, determinant identification or arbitrary comparison map is supplied. -/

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

local instance originalConormalExactClosed : IsClosedImmersion i :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

/-- The same two original geometric arrows, with their proved zero composite. -/
def complexFibreOriginalConormalSequence : ShortComplex (complexFibre C σ).Modules :=
  ShortComplex.mk (originalConormalDifferential gY i)
    (originalSameBaseKaehlerProjection gY gX i hi) (by
      rw [originalSameBaseKaehlerProjection]
      exact originalConormalDifferential_projection_zero gY gX i
        (originalSameBaseKaehlerProjection_square gY gX i hi))

/-- Short exactness of the literal original conormal sequence on the smooth
complex fibre. Singular arithmetic-fibre injectivity is not asserted. -/
theorem complexFibreOriginalConormalSequence_shortExact
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalConormalSequence C σ).ShortExact := by
  let S := complexFibreOriginalConormalSequence C σ
  have hC : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    originalGlobalConormalIsCokernel gY gX i hi
  exact {
    exact := S.exact_of_g_is_cokernel hC
    mono_f := complexFibreOriginalConormal_mono C σ hSmooth
    epi_g := epi_of_isColimit_cofork hC }

end ArithCoh.Archimedean
