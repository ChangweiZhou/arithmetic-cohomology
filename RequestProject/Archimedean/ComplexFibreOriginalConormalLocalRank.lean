import RequestProject.Archimedean.ComplexFibreOriginalConormalProjective
import RequestProject.Archimedean.AffinePrincipalKaehlerTensorBasis
import RequestProject.Archimedean.FiniteProjectivePrincipalTensorBasis
import RequestProject.Archimedean.SplitCotangentBaseChange
import RequestProject.Archimedean.ConormalAdjunctionNormalization
import Mathlib.RingTheory.TensorProduct.Finite

/-!
Actual local conormal rank from the original smooth cotangent row.
The common principal neighborhoods and both module bases are constructed.
The nonzero localization is justified by the original point, and rank
comparison derives n + 1 = C.dimension rather than assuming codimension.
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
local instance originalLocalRankClosed : IsClosedImmersion i :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ
local instance originalLocalRankAmbientScalar (j : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ j) :=
  (gY).sectionsAlgebra (complexProjectiveAmbientChartOpen C σ j)
local instance originalLocalRankCurveScalar (j : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, i ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ j) :=
  (gX).sectionsAlgebra (i ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ j)

/-- Near every original point of the chart, common actual localized conormal
and quotient bases have cardinalities satisfying the proved rank equation. -/
theorem complexFibreOriginalConormal_exists_local_rank
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (j : Fin (C.dimension + 1)) (x : complexFibre C σ)
    (hx : x ∈ i ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ j) :
    let U := complexProjectiveAmbientChartOpen C σ j
    let V := i ⁻¹ᵁ U
    let A := Γ(complexFibre C σ, V)
    let P := originalClosedImmersionAffineExtension gY gX i hi U
      (complexProjectiveAmbientChart_isAffine C σ j)
    ∃ a : A, x ∈ (complexFibre C σ).basicOpen a ∧
      let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
      letI : Algebra A S :=
        (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
      ∃ p : PrimeSpectrum S,
        (((complexProjectiveAmbientChart_isAffine C σ j).preimage i).basicOpen a).fromSpec p = x ∧
        ∃ r : S, r ∉ p.asIdeal ∧ ∃ n : ℕ, n + 1 = C.dimension ∧
          Nonempty (Module.Basis (Fin n) (Localization (Submonoid.powers r))
            (Localization (Submonoid.powers r) ⊗[S] (S ⊗[A] P.Cotangent))) ∧
          Nonempty (Module.Basis (Fin 1) (Localization (Submonoid.powers r))
            (Localization (Submonoid.powers r) ⊗[S]
              (S ⊗[A] KaehlerDifferential ℂ A))) := by
  let U := complexProjectiveAmbientChartOpen C σ j
  let V := i ⁻¹ᵁ U
  have hV : IsAffineOpen V := (complexProjectiveAmbientChart_isAffine C σ j).preimage i
  let A := Γ(complexFibre C σ, V)
  let P := originalClosedImmersionAffineExtension gY gX i hi U
    (complexProjectiveAmbientChart_isAffine C σ j)
  obtain ⟨a, hxa, ⟨q₀⟩⟩ := exists_affine_principalKaehlerTensorBasis
    gX (complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth) V hV x hx
  refine ⟨a, hxa, ?_⟩
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  letI : Algebra A S :=
    (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
  have hW := hV.basicOpen a
  have hxrange : x ∈ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    exact hxa
  obtain ⟨p, hp⟩ := hxrange
  letI : Module.Finite A P.Cotangent :=
    (complexFibreOriginalConormal_finite_projective C σ hSmooth j).1
  letI : Module.Projective A P.Cotangent :=
    (complexFibreOriginalConormal_finite_projective C σ hSmooth j).2
  obtain ⟨r, hr, n, ⟨b⟩, ⟨q⟩⟩ :=
    finiteProjective_rankOne_exists_common_principal_bases (N := S ⊗[A] P.Cotangent) p q₀
  let T := Localization (Submonoid.powers r)
  have hle : Submonoid.powers r ≤ p.asIdeal.primeCompl := Submonoid.powers_le.mpr hr
  letI : Nontrivial T :=
    (IsLocalization.toLocalizationMap (Submonoid.powers r) T).nontrivial
      (fun h => (hle h) p.asIdeal.zero_mem)
  letI := complexFibreOriginalPreimageSection_smooth C σ hSmooth U
    (complexProjectiveAmbientChart_isAffine C σ j)
  let E₀ := P.exact_cotangentComplex_toKaehler.splitInjectiveEquiv
    P.toKaehler_surjective (quotientSmoothCotangentRetraction P)
  let E₁ := splitCotangentBaseChange (S := S) E₀.val
  let E₂ := splitCotangentBaseChange (S := T) E₁
  obtain ⟨B₀⟩ := complexFibreOriginalCotangentSpace_exists_basis C σ j
  let B : Module.Basis (Fin C.dimension) T
      (T ⊗[S] (S ⊗[A] P.CotangentSpace)) :=
    Algebra.TensorProduct.basis T (Algebra.TensorProduct.basis S B₀)
  have hd : n + 1 = C.dimension := conormalAdaptedBasis_card b q E₂ B
  exact ⟨p, hp, r, hr, n, hd, ⟨b⟩, ⟨q⟩⟩

end ArithCoh.Archimedean
