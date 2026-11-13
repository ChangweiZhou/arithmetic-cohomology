import RequestProject.Archimedean.ComplexFibreCommonCotangentFrames
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The two localizations used for the actual adjunction define an original
scheme open immersion. The produced nonvanishing conditions lift the
original curve point to this final affine neighborhood. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

 def complexFibreLocalAdjunctionChartMap (i : Fin (C.dimension + 1))
    (a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
    (r : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)) :
    Spec (CommRingCat.of (Localization (Submonoid.powers r))) ⟶ complexFibre C σ :=
  Spec.map (CommRingCat.ofHom
    (algebraMap Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
      (Localization (Submonoid.powers r)))) ≫
    ((complexFibreCurveChart_isAffineOpen C σ i).basicOpen a).fromSpec

 instance complexFibreLocalAdjunctionChart_isOpenImmersion
    (i : Fin (C.dimension + 1))
    (a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
    (r : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)) :
    IsOpenImmersion (complexFibreLocalAdjunctionChartMap C σ i a r) := by
  unfold complexFibreLocalAdjunctionChartMap
  infer_instance

 theorem complexFibreLocalAdjunctionChart_mem_range
    (i : Fin (C.dimension + 1))
    (a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
    (r : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a))
    (p : PrimeSpectrum Γ(complexFibre C σ, (complexFibre C σ).basicOpen a))
    (hr : r ∉ p.asIdeal) :
    ((complexFibreCurveChart_isAffineOpen C σ i).basicOpen a).fromSpec p ∈
      Set.range (complexFibreLocalAdjunctionChartMap C σ i a r) := by
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  let T := Localization (Submonoid.powers r)
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap S T)) := by
    rw [PrimeSpectrum.localization_away_comap_range T r]
    exact hr
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, ?_⟩
  change ((complexFibreCurveChart_isAffineOpen C σ i).basicOpen a).fromSpec
    (PrimeSpectrum.comap (algebraMap S T) q) = _
  rw [hq]

end ArithCoh.Archimedean
