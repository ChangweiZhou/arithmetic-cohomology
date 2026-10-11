module

public import RequestProject.Archimedean.ComplexFibreScalarFormEnergyIntegral
public import RequestProject.Archimedean.ComplexFibreGlobalAreaCompactChart

/-! The literal energy of an original smooth scalar form outside a compact
coordinate region is total energy minus its actual unpartitioned chart energy.
The remainder is proved nonnegative, with no Green-positivity assumption. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorFormEnergyTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance exteriorFormEnergyMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance exteriorFormEnergyBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Exact original scalar-form energy on the inverse image of a compact
coordinate region; the area factor cancels by a proved chart identity. -/
theorem complexFibreScalarFormEnergyDensity_compact_integral
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ p in (complexFibreLineFrameChart C σ hSmooth O j).symm '' B,
      (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      ∫ z in B, (Complex.normSq
        (complexFibreOriginalScalarFormCoefficient C σ hSmooth form j z) : ℂ) := by
  rw [complexFibreGlobalAreaMeasure_compact_chart_integral C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth _) j B hB hBj]
  apply setIntegral_congr_fun hB.isClosed.measurableSet
  intro z hz
  have he := complexFibreScalarFormEnergyDensity_in_chart C σ hSmooth A form j z (hBj hz)
  change (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val
    ((complexFibreLineFrameChart C σ hSmooth O j).symm z) = _ at he
  dsimp only
  rw [he, complexFibreScalarFormEnergyCoefficient]
  have hA : (A.weight j z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.positive j z (hBj hz)).ne'
  field_simp [hA]

/-- The actual exterior integral is total original form energy minus the
unpartitioned coordinate integral. -/
theorem complexFibreScalarFormEnergyDensity_exterior_integral
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ p in ((complexFibreLineFrameChart C σ hSmooth O j).symm '' B)ᶜ,
      (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      complexFibreIntegratedScalarFormPairing C σ hSmooth P form form -
        ∫ z in B, (Complex.normSq
          (complexFibreOriginalScalarFormCoefficient C σ hSmooth form j z) : ℂ) := by
  letI := complexRationalPoint_t2Space C σ
  have hS := (hB.image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth O j).symm.continuousOn.mono hBj)).isClosed.measurableSet
  rw [setIntegral_compl hS (complexFibreScalarFormEnergyDensity_integrable C σ hSmooth P A form),
    complexFibreScalarFormEnergyDensity_integral C σ hSmooth P A form,
    complexFibreScalarFormEnergyDensity_compact_integral C σ hSmooth P A form j B hB hBj]

include A

/-- Positivity of the genuine exterior energy, derived from the global
pointwise nonnegative density rather than postulated as an operator premise. -/
theorem complexFibreScalarFormEnergyDensity_exterior_nonneg
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    0 ≤ (complexFibreIntegratedScalarFormPairing C σ hSmooth P form form -
      ∫ z in B, (Complex.normSq
        (complexFibreOriginalScalarFormCoefficient C σ hSmooth form j z) : ℂ)).re := by
  rw [← complexFibreScalarFormEnergyDensity_exterior_integral C σ hSmooth P A form j B hB hBj]
  let S := ((complexFibreLineFrameChart C σ hSmooth O j).symm '' B)ᶜ
  let μ := complexFibreGlobalAreaMeasure C σ hSmooth O P A
  let E := (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val
  change 0 ≤ (∫ p in S, E p ∂μ).re
  have hi : IntegrableOn E S μ :=
    (complexFibreScalarFormEnergyDensity_integrable C σ hSmooth P A form).integrableOn
  have hr : (∫ p in S, (E p).re ∂μ) = (∫ p in S, E p ∂μ).re := integral_re hi
  rw [← hr]
  exact integral_nonneg (complexFibreScalarFormEnergyDensity_nonneg C σ hSmooth A form)

end ArithCoh.Archimedean
